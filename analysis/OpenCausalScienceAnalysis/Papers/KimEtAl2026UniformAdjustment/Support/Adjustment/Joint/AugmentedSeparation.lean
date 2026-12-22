import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.ConditionIICore
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.MActiveWalks

/-!
Ancestral augmented-graph characterization for directed/bidirected
m-separation. Collapse active walks into collider sections in the forward
direction. In the reverse direction, expand augmented edges, then repair
a closed collider at an endpoint ancestor by a directed frontWalk or suffix.
-/

namespace NPAdjustment.ConditionII

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open CtfLean.MActiveWalks NPAdjustment.HiddenTerminalCuts

variable {V : Type}

private theorem find_collider_section {g : Diagram V} {z within : V → Prop}
    {x y : V} {a b : Bool} {inside : List V}
    (w : MixedWalk g (ActiveAt g z) x a y b inside) (hw : ∀ v ∈ inside, within v) :
    ColliderWalk g within x a y b inside ∨
      ∃ v i o left right, inside = left ++ v :: right ∧
        ColliderWalk g within x a v i left ∧ ¬ z v ∧
        MixedWalk g (ActiveAt g z) v o y b right := by
  induction w with
  | edge h => exact .inl (.single h)
  | @prepend x mid y a i o b rest edge turn tail ih =>
    by_cases h : i = true ∧ o = true
    · obtain ⟨rfl, rfl⟩ := h
      have midIn := hw mid List.mem_cons_self
      rcases ih (fun v hv => hw v (List.mem_cons_of_mem mid hv)) with
        pure | ⟨v, a', b', left, right, shape, frontWalk, outside, suffix⟩
      · exact .inl (.prepend edge midIn pure)
      · exact .inr ⟨v, a', b', mid :: left, right, congrArg (List.cons mid) shape,
          .prepend edge midIn frontWalk, outside, suffix⟩
    · exact .inr ⟨mid, i, o, [], rest, rfl, .single edge, turn.2 h, tail⟩

private theorem augmented_step_of_collider {g : Diagram V} {within z : V → Prop}
    {x y : V} {a b : Bool} {inside : List V}
    (h : ColliderWalk g within x a y b inside)
    (hx : within x) (hy : within y) (zx : ¬ z x) (zy : ¬ z y) :
    Reach (avoiding (augment g within) z) x y := by
  by_cases same : x = y
  · subst y
    exact .refl
  · obtain ⟨a', b', left, path, _, _⟩ := simplify_collider_walk h same
    exact .step .refl (.inl ⟨zx, zy, hx, hy, a', b', left, path⟩)

private theorem compress_active_walk {g : Diagram V} {within z : V → Prop}
    {x y : V} {a b : Bool} {inside : List V}
    (w : MixedWalk g (ActiveAt g z) x a y b inside)
    (hx : within x) (hy : within y) (hw : ∀ v ∈ inside, within v)
    (zx : ¬ z x) (zy : ¬ z y) :
    Reach (avoiding (augment g within) z) x y := by
  rcases find_collider_section w hw with
    pure | ⟨v, _, _, left, right, shape, frontWalk, outside, suffix⟩
  · exact augmented_step_of_collider pure hx hy zx zy
  · have hv : within v := hw v (shape.symm ▸ List.mem_append_right left List.mem_cons_self)
    have hr : ∀ u ∈ right, within u := by
      intro u hu
      exact hw u (shape.symm ▸ List.mem_append_right left (List.mem_cons_of_mem v hu))
    exact (augmented_step_of_collider frontWalk hx hv zx outside).append
      (compress_active_walk suffix hv hy hr outside zy)
termination_by inside.length
decreasing_by
  simp only [shape, List.length_append, List.length_cons]
  omega

private theorem mconnection_implies_augmented {g : Diagram V} {s t : V} {z : V → Prop}
    (zs : ¬ z s) (zt : ¬ z t) (h : MConnected g z s t) :
    Reach (avoiding (augment g (AncestorClosure g s t z)) z) s t := by
  obtain ⟨a, b, inside, w, _⟩ := h
  refine compress_active_walk w ⟨s, .inl rfl, .refl _⟩ ⟨t, .inr (.inl rfl), .refl _⟩ ?_ zs zt
  intro v hv
  rcases active_interior_ancestry w hv with (hs | ht) | ⟨c, hc, hpath⟩
  · exact ⟨s, .inl rfl, hs⟩
  · exact ⟨t, .inr (.inl rfl), ht⟩
  · exact ⟨c, .inr (.inr hc), hpath⟩

/-- Interior noncolliders obey the original conditioning set, but a
collider is initially permitted to be an ancestor of either endpoint. -/
private def LooseAt (g : Diagram V) (s t : V) (z : V → Prop) (v : V) (i o : Bool) : Prop :=
  (i = true ∧ o = true → AncestorClosure g s t z v) ∧
  (¬ (i = true ∧ o = true) → ¬ z v)

private theorem collider_to_loose {g : Diagram V} {z : V → Prop} {s t x y : V}
    {a b : Bool} {inside : List V}
    (w : ColliderPath g (AncestorClosure g s t z) x a y b inside) :
    MixedWalk g (LooseAt g s t z) x a y b inside := by
  induction w with
  | single _ hmarked => exact .edge hmarked
  | prepend _ _ _ hmarked vertex _ ih =>
    exact .prepend hmarked ⟨fun _ => vertex, fun h => (h ⟨rfl, rfl⟩).elim⟩ ih

private theorem expand_augmented {g : Diagram V} {s t x : V} {z : V → Prop}
    (h : Reach (avoiding (augment g (AncestorClosure g s t z)) z) s x) :
    x = s ∨ ∃ a b inside, MixedWalk g (LooseAt g s t z) s a x b inside := by
  induction h with
  | refl => exact .inl rfl
  | @step x y _ edge ih =>
    have dir : avoiding (augment g (AncestorClosure g s t z)) z x y := by
      rcases edge with e | ⟨ny, nx, a⟩
      · exact e
      · exact ⟨nx, ny, augment_symm a⟩
    obtain ⟨nx, _, hx, _, a', b', inside, p⟩ := dir
    have after := collider_to_loose p
    rcases ih with atStart | ⟨a, b, l, before⟩
    · subst x
      exact .inr ⟨_, _, _, after⟩
    · exact .inr ⟨_, _, _, before.join ⟨fun _ => hx, fun _ => nx⟩ after⟩

private theorem directed_active_walk {g : Diagram V} {z : V → Prop} {x y : V}
    (closed : ¬ AncestorOfCondition g z x) (h : Ancestor g.directed x y)
    (hne : x ≠ y) : ∃ l, MixedWalk g (ActiveAt g z) x false y true l := by
  induction h with
  | refl => exact (hne rfl).elim
  | @tail mid y first edge ih =>
    let last : MixedWalk g (ActiveAt g z) mid false y true [] :=
      .edge (.inl ⟨rfl, rfl, edge⟩)
    by_cases same : x = mid
    · subst mid
      exact ⟨[], last⟩
    · obtain ⟨l, before⟩ := ih same
      have outside : ¬ z mid := fun hm => closed ⟨mid, hm, first⟩
      exact ⟨_, before.join ⟨(fun h => by cases h.2), fun _ => outside⟩ last⟩

/-- At the first endpoint of the remaining walk, there is either no frontWalk
or an already active frontWalk and an already active joining turn. -/
private def Ready (g : Diagram V) (z : V → Prop) (s x : V) (out : Bool) : Prop :=
  x = s ∨ ∃ a i l, MixedWalk g (ActiveAt g z) s a x i l ∧ ActiveAt g z x i out

private theorem push_edge {g : Diagram V} {z : V → Prop} {s x y : V} {a b : Bool}
    (r : Ready g z s x a) (h : markedEdge g x a y b) :
    ∃ p l, MixedWalk g (ActiveAt g z) s p y b l := by
  rcases r with src | ⟨p, i, l, before, turn⟩
  · subst x
    exact ⟨a, [], .edge h⟩
  · exact ⟨p, _, before.join turn (.edge h)⟩

private theorem repair_loose_walk {g : Diagram V} {z : V → Prop} {s t x e : V}
    {a b : Bool} {inside : List V}
    (w : MixedWalk g (LooseAt g s t z) x a e b inside)
    (ends : e = t) (r : Ready g z s x a) : ActiveWalk g z s t := by
  induction w with
  | @edge x e a b mark =>
    obtain ⟨p, l, w⟩ := push_edge r mark
    subst e
    exact ⟨p, b, l, w⟩
  | @prepend x m e a i o b rest mark loose tail ih =>
    obtain ⟨p, before, frontWalk⟩ := push_edge r mark
    by_cases active : ActiveAt g z m i o
    · exact ih ends (.inr ⟨p, i, before, frontWalk, active⟩)
    · have heads : i = true ∧ o = true :=
        Classical.byContradiction fun no => active ⟨fun h => (no h).elim, loose.2⟩
      have closed : ¬ AncestorOfCondition g z m := by
        intro openAt
        exact active ⟨fun _ => openAt, fun h => (h heads).elim⟩
      have notZ : ¬ z m := fun hm => closed ⟨m, hm, .refl _⟩
      obtain ⟨v, atEnd | atOther | hv, ances⟩ := loose.1 heads
      · subst v
        by_cases same : m = s
        · exact ih ends (.inl same)
        · obtain ⟨l, backwards⟩ := directed_active_walk closed ances same
          exact ih ends (.inr ⟨true, false, l.reverse, backwards.reverse_active,
            ⟨(fun h => by cases h.1), fun _ => notZ⟩⟩)
      · subst v
        by_cases same : m = t
        · exact ⟨p, i, before, same ▸ frontWalk⟩
        · obtain ⟨l, forwards⟩ := directed_active_walk closed ances same
          exact ⟨p, true, _, frontWalk.join
            ⟨(fun h => by cases h.2), fun _ => notZ⟩ forwards⟩
      · exact (closed ⟨v, hv, ances⟩).elim

theorem augmented_characterization (g : Diagram V) : AugmentedCharacterization g := by
  intro s t z hne zs zt
  constructor
  · exact mconnection_implies_augmented zs zt
  · intro h
    rcases expand_augmented h with hsame | ⟨a, b, inside, w⟩
    · exact (hne hsame.symm).elim
    · exact (active_walk_iff_mconnected g z s t hne).mp (repair_loose_walk w rfl (.inl rfl))

end NPAdjustment.ConditionII

#print axioms NPAdjustment.ConditionII.augmented_characterization
