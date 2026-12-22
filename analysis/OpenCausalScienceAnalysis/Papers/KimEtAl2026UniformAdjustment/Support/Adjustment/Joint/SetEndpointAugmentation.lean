import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.AugmentedSeparation

namespace NPAdjustment.SetEndpointAugmentation

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open CtfLean.MActiveWalks NPAdjustment.ConditionII NPAdjustment.HiddenTerminalCuts

variable {V : Type}

def closure (g : Diagram V) (sources : V → Prop) (target : V) (selected : V → Prop) (v : V) : Prop :=
  ∃ u, (sources u ∨ u = target ∨ selected u) ∧ Ancestor g.directed v u

def separated (g : Diagram V) (sources : V → Prop) (target : V) (selected : V → Prop) : Prop :=
  ∀ a, sources a → MSeparated g selected a target

theorem closure_mono {g : Diagram V} {sources selected larger : V → Prop} {target : V}
    (included : Subset selected larger) :
    Subset (closure g sources target selected) (closure g sources target larger) := by
  rintro _ ⟨u, seed | seed | seed, p⟩
  · exact ⟨u, .inl seed, p⟩
  · exact ⟨u, .inr (.inl seed), p⟩
  · exact ⟨u, .inr (.inr (included seed)), p⟩

theorem pair_closure_subset {g : Diagram V} {sources selected : V → Prop} {a target : V}
    (ha : sources a) : Subset (AncestorClosure g a target selected) (closure g sources target selected) := by
  rintro _ ⟨u, h | h | h, p⟩
  · exact ⟨u, .inl (h.symm ▸ ha), p⟩
  · exact ⟨u, .inr (.inl h), p⟩
  · exact ⟨u, .inr (.inr h), p⟩

private def Loose (g : Diagram V) (sources : V → Prop) (target : V)
    (selected : V → Prop) (v : V) (i o : Bool) : Prop :=
  (i = true ∧ o = true → closure g sources target selected v) ∧
  (¬ (i = true ∧ o = true) → ¬ selected v)

private theorem loose_of_collider_path {g : Diagram V} {sources selected : V → Prop}
    {target x y : V} {i o : Bool} {inside : List V}
    (path : ColliderPath g (closure g sources target selected) x i y o inside) :
    MixedWalk g (Loose g sources target selected) x i y o inside := by
  induction path with
  | single _ mark => exact .edge mark
  | prepend _ _ _ mark here _ ih =>
    exact .prepend mark ⟨fun _ => here, fun no => (no ⟨rfl, rfl⟩).elim⟩ ih

private theorem expand_reach {g : Diagram V} {sources selected : V → Prop} {target a x : V}
    (reachable : Reach (avoiding (augment g (closure g sources target selected)) selected) a x) :
    x = a ∨ ∃ i o inside, MixedWalk g (Loose g sources target selected) a i x o inside := by
  induction reachable with
  | refl => exact .inl rfl
  | @step x y _ edge ih =>
    have link : avoiding (augment g (closure g sources target selected)) selected x y := by
      rcases edge with advance | ⟨hy, hx, back⟩
      · exact advance
      · exact ⟨hx, hy, augment_symm back⟩
    obtain ⟨hx, _, xWithin, _, i, o, inside, path⟩ := link
    have after := loose_of_collider_path path
    rcases ih with atStart | ⟨_, _, _, before⟩
    · subst x
      exact .inr ⟨_, _, _, after⟩
    · exact .inr ⟨_, _, _, before.join ⟨fun _ => xWithin, fun _ => hx⟩ after⟩

private theorem directed_active_walk {g : Diagram V} {selected : V → Prop} {x y : V}
    (closed : ¬ AncestorOfCondition g selected x) (path : Ancestor g.directed x y)
    (different : x ≠ y) : ∃ inside, MixedWalk g (ActiveAt g selected) x false y true inside := by
  induction path with
  | refl => exact (different rfl).elim
  | @tail middle y before edge ih =>
    let last : MixedWalk g (ActiveAt g selected) middle false y true [] :=
      .edge (.inl ⟨rfl, rfl, edge⟩)
    by_cases same : x = middle
    · subst middle
      exact ⟨[], last⟩
    · obtain ⟨inside, walk⟩ := ih same
      have outside : ¬ selected middle := fun hm => closed ⟨middle, hm, before⟩
      have turn : ActiveAt g selected middle true false := by
        constructor
        · intro impossible
          cases impossible.2
        · exact fun _ => outside
      exact ⟨_, walk.join turn last⟩

/-- A prefix may begin at any source. When a closed collider reaches a
source, its reverse directed route can replace the prefix. -/
private def Ready (g : Diagram V) (sources selected : V → Prop) (x : V) (out : Bool) : Prop :=
  sources x ∨ ∃ s i m inside, sources s ∧
    MixedWalk g (ActiveAt g selected) s i x m inside ∧ ActiveAt g selected x m out

private theorem push_edge {g : Diagram V} {sources selected : V → Prop} {x y : V} {i o : Bool}
    (ready : Ready g sources selected x i) (edge : markedEdge g x i y o) :
    ∃ s first inside, sources s ∧ MixedWalk g (ActiveAt g selected) s first y o inside := by
  rcases ready with hx | ⟨s, first, _, inside, hs, before, turn⟩
  · exact ⟨x, i, [], hx, .edge edge⟩
  · exact ⟨s, first, _, hs, before.join turn (.edge edge)⟩

private theorem repair {g : Diagram V} {sources selected : V → Prop} {target x e : V}
    {i o : Bool} {inside : List V}
    (walk : MixedWalk g (Loose g sources target selected) x i e o inside)
    (ends : e = target) (ready : Ready g sources selected x i) :
    ∃ s, sources s ∧ ActiveWalk g selected s target := by
  induction walk with
  | @edge x e i o mark =>
    obtain ⟨s, first, inside, hs, w⟩ := push_edge ready mark
    subst e
    exact ⟨s, hs, first, o, inside, w⟩
  | @prepend x middle e i incoming outgoing o rest mark loose _ ih =>
    obtain ⟨s, first, before, hs, front⟩ := push_edge ready mark
    by_cases active : ActiveAt g selected middle incoming outgoing
    · exact ih ends (.inr ⟨s, first, incoming, before, hs, front, active⟩)
    · have heads : incoming = true ∧ outgoing = true :=
        Classical.byContradiction fun no => active ⟨fun h => (no h).elim, loose.2⟩
      have closed : ¬ AncestorOfCondition g selected middle := by
        intro opened
        exact active ⟨fun _ => opened, fun no => (no heads).elim⟩
      have outside : ¬ selected middle := fun hv => closed ⟨middle, hv, .refl _⟩
      obtain ⟨v, seed | seed | seed, reaches⟩ := loose.1 heads
      · by_cases same : middle = v
        · exact ih ends (.inl (same.symm ▸ seed))
        · obtain ⟨inside, backwards⟩ := directed_active_walk closed reaches same
          have turn : ActiveAt g selected middle false outgoing := by
            constructor
            · intro impossible
              cases impossible.1
            · exact fun _ => outside
          exact ih ends (.inr ⟨v, true, false, inside.reverse, seed, backwards.reverse_active, turn⟩)
      · subst v
        by_cases same : middle = target
        · exact ⟨s, hs, first, incoming, before, same ▸ front⟩
        · obtain ⟨_, forwards⟩ := directed_active_walk closed reaches same
          have turn : ActiveAt g selected middle incoming false := by
            constructor
            · intro impossible
              cases impossible.2
            · exact fun _ => outside
          exact ⟨s, hs, first, true, _, front.join turn forwards⟩
      · exact (closed ⟨v, seed, reaches⟩).elim

/-- Set-to-singleton m-separation uses a *shared* augmented graph formed
from the ancestors of all the sources, the target and the conditioning set. -/
theorem separated_iff_no_augmented_reach (g : Diagram V) (sources selected : V → Prop)
    (target : V) (different : ¬ sources target) (targetOutside : ¬ selected target)
    (sourceOutside : ∀ a, sources a → ¬ selected a) :
    separated g sources target selected ↔ ∀ a, sources a →
      ¬ Reach (avoiding (augment g (closure g sources target selected)) selected) a target := by
  constructor
  · intro sep a ha reaches
    rcases expand_reach reaches with same | ⟨i, o, inside, walk⟩
    · exact different (same.symm ▸ ha)
    · obtain ⟨s, hs, active⟩ := repair walk rfl (.inl ha)
      have ne : s ≠ target := fun e => different (e ▸ hs)
      exact sep s hs ((active_walk_iff_mconnected _ _ _ _ ne).mp active)
  · intro noReach a ha connected
    have ne : a ≠ target := fun e => different (e ▸ ha)
    apply noReach a ha
    have pairReach := (augmented_characterization g a target selected ne
      (sourceOutside a ha) targetOutside).mp connected
    apply Reach.inclusion _ pairReach
    rintro x y ⟨hx, hy, link⟩
    exact ⟨hx, hy, augment_mono (pair_closure_subset ha) link⟩

end NPAdjustment.SetEndpointAugmentation

#print axioms NPAdjustment.SetEndpointAugmentation.separated_iff_no_augmented_reach
