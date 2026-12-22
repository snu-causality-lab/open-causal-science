import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.SufficiencyPaths

/-!
# The augmented outcome boundary

Proves the inclusion needed from the manuscript's general-boundary
equation. The proof takes the last visit to a causal root on an actual
marked collider path, rules out treatment and outgoing root arrows,
and examines the last mark for a collider or its parent.
-/

namespace NPAdjustment.ConditionII

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open NPAdjustment.HiddenTerminalCuts

variable {V : Type} {g : Diagram V} {a y : V}

def OutcomeOutside (within roots : V → Prop) (a : V) (v : V) : Prop :=
  within v ∧ ¬ roots v ∧ v ≠ a

def BoundaryColliders (h : Diagram V) (within roots : V → Prop) (a : V) : V → Prop :=
  AncestralCollider h roots (OutcomeOutside within roots a)

/-- The ancestor graph of a valid set has no forbidden vertices outside
the treatment and the proper causal vertices. -/
theorem ancestral_outside_roots_eligible {rank : V → Nat} (order : Ranking g rank)
    {z : V → Prop} (zAllowed : ∀ x, z x → Eligible g a y x)
    {v : V} (outside : OutcomeOutside
      (AncestorClosure (backdoor g a (CausalRoot g a y)) a y z)
      (CausalRoot g a y) a v) : Eligible g a y v := by
  refine ⟨outside.2.2, ?_⟩
  intro w root fromW
  have ancestorOfV : Ancestor g.directed a v := ancestor_trans root.2.1 fromW
  have rankStrict := proper_ancestor_rank_lt order ancestorOfV outside.2.2.symm
  obtain ⟨x, seed, toSeed⟩ := outside.1
  have route := backdoor_ancestor_to_original toSeed
  rcases seed with hA | hY | hz
  · subst x
    exact Nat.not_le_of_gt rankStrict (ancestor_rank_le order route)
  · subst x
    exact outside.2.1 ⟨outside.2.2, ancestorOfV, route⟩
  · exact (zAllowed x hz).2 w root (ancestor_trans fromW route)

theorem collider_walk_refines {old new : V → Prop} {s t : V} {i o : Bool}
    {inside : List V} (path : ColliderWalk g old s i t o inside)
    (refineMember : ∀ v ∈ inside, old v → new v) : ColliderWalk g new s i t o inside := by
  induction path with
  | single edge => exact .single edge
  | prepend edge ok _ ih =>
      exact .prepend edge (refineMember _ List.mem_cons_self ok)
        (ih (fun v mem => refineMember v (List.mem_cons_of_mem _ mem)))

theorem collider_prefix_at_inner {within : V → Prop} {s t v : V} {i o : Bool}
    {inside : List V} (path : ColliderWalk g within s i t o inside) (member : v ∈ inside) :
    ∃ nearer, ColliderWalk g within s i v true nearer := by
  induction path with
  | single _ => exact (List.not_mem_nil member).elim
  | prepend edge here _ ih =>
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨[], .single edge⟩
      · obtain ⟨nearer, prefixWalk⟩ := ih later
        exact ⟨_, .prepend edge here prefixWalk⟩

theorem collider_last_root_suffix {within roots : V → Prop} {s t : V} {i o : Bool}
    {inside : List V} (walk : ColliderWalk g within s i t o inside) :
    ColliderWalk g (fun v => within v ∧ ¬ roots v) s i t o inside ∨
      ∃ w, roots w ∧ within w ∧ ∃ first suffix,
        ColliderWalk g (fun v => within v ∧ ¬ roots v) w first t o suffix := by
  induction walk with
  | single e => exact .inl (.single e)
  | @prepend s i v t o inner e mid rest ih =>
      rcases ih with clean | found
      · by_cases isRoot : roots v
        · exact .inr ⟨_, isRoot, mid, _, _, clean⟩
        · exact .inl (.prepend e ⟨mid, isRoot⟩ clean)
      · exact .inr found

theorem collider_departure_head {within : V → Prop} {s t : V} {i o : Bool}
    {inside : List V} (path : ColliderWalk g within s i t o inside)
    (noForward : ∀ v, (within v ∨ v = t) → ¬ g.directed s v) : i = true := by
  cases path with
  | single e =>
      rcases e with fwd | rev | spouse
      · exact (noForward _ (.inr rfl) fwd.2.2).elim
      · exact rev.1
      · exact spouse.1
  | prepend e here _ =>
      rcases e with fwd | rev | spouse
      · exact (noForward _ (.inl here) fwd.2.2).elim
      · exact rev.1
      · exact spouse.1

/-- If the final mark is a tail, its directed parent arrow either reaches
the first endpoint directly or points to the last internal vertex. -/
theorem collider_arrival_tail_parent {within : V → Prop} {s t : V} {i o : Bool}
    {inside : List V} (walk : ColliderWalk g within s i t o inside) (tail : o = false) :
    g.directed t s ∨
      ∃ c, within c ∧ g.directed t c ∧ ∃ interior, ColliderWalk g within s i c true interior := by
  induction walk with
  | single e =>
      rcases e with fwd | rev | spouse
      · have impossible := tail.symm.trans fwd.2.1
        cases impossible
      · exact .inl rev.2.2
      · have impossible := tail.symm.trans spouse.2.1
        cases impossible
  | prepend e mid _ ih =>
      rcases ih tail with direct | ⟨c, hc, edge, rest, shorter⟩
      · exact .inr ⟨_, mid, direct, [], .single e⟩
      · exact .inr ⟨c, hc, edge, _ :: rest, .prepend e mid shorter⟩

theorem y_in_causal_roots (different : a ≠ y) (causal : Ancestor g.directed a y) :
    CausalRoot g a y y := ⟨different.symm, causal, .refl y⟩

theorem treatment_cannot_augment_to_root {rank : V → Nat} (order : Ranking g rank)
    (different : a ≠ y)
    (augmentSep : AugmentedCharacterization (backdoor g a (CausalRoot g a y)))
    {z : V → Prop} (allowed : ∀ v, z v → Eligible g a y v)
    (valid : MSeparated (backdoor g a (CausalRoot g a y)) z a y)
    {w : V} (root : CausalRoot g a y w) :
    ¬ augment (backdoor g a (CausalRoot g a y))
      (AncestorClosure (backdoor g a (CausalRoot g a y)) a y z) a w := by
  intro adj
  have noA : ¬ z a := fun h => (allowed a h).1 rfl
  have noW : ¬ z w := fun h => (allowed w h).2 w root (.refl w)
  have yRoot : CausalRoot g a y y := y_in_causal_roots different
    (ancestor_trans root.2.1 root.2.2)
  have noY : ¬ z y := fun h => (allowed y h).2 y yRoot (.refl y)
  let h := backdoor g a (CausalRoot g a y)
  have first : Reach (avoiding (augment h (AncestorClosure h a y z)) z) a w :=
    .step .refl (.inl ⟨noA, noW, adj⟩)
  have last := root_reaches_outcome_avoiding_core order (fun v hv => (allowed v hv).2) root
  exact valid ((augmentSep a y z different noA noY).mpr (Reach.append first last))

theorem reverse_bidirected_collider_walk {within : V → Prop} {s t : V}
    {inside : List V} (walk : ColliderWalk g within s true t true inside) (different : s ≠ t) :
    ∃ internal, ColliderPath g within t true s true internal := by
  obtain ⟨i, o, inner, p, first, last⟩ := simplify_collider_walk walk.reverse different.symm
  rw [first rfl, last rfl] at p
  exact ⟨inner, p⟩

/-- Actual outcome-boundary inclusion for a valid Z. -/
theorem outcome_boundary_inclusion {rank : V → Nat} (order : Ranking g rank)
    (different : a ≠ y)
    (augmentSep : AugmentedCharacterization (backdoor g a (CausalRoot g a y)))
    {z : V → Prop} (allowed : ∀ v, z v → Eligible g a y v)
    (valid : MSeparated (backdoor g a (CausalRoot g a y)) z a y)
    {w x : V} (root : CausalRoot g a y w) (outside : ¬ CausalRoot g a y x)
    (adj : augment (backdoor g a (CausalRoot g a y))
      (AncestorClosure (backdoor g a (CausalRoot g a y)) a y z) w x) :
    let h := backdoor g a (CausalRoot g a y)
    let within := AncestorClosure h a y z
    let colliders := BoundaryColliders h within (CausalRoot g a y) a
    ParentCore g a y x ∨ colliders x ∨ ParentsOf h colliders x := by
  let h := backdoor g a (CausalRoot g a y)
  let roots := CausalRoot g a y
  let within := AncestorClosure h a y z
  let ext := OutcomeOutside within roots a
  have xNotA : x ≠ a := by
    intro same
    subst x
    exact treatment_cannot_augment_to_root order different augmentSep allowed valid root (augment_symm adj)
  obtain ⟨wIn, xIn, i, o, ls, path⟩ := adj
  have xOutside : ext x := ⟨xIn, outside, xNotA⟩
  have xAllowed := ancestral_outside_roots_eligible order allowed xOutside
  have trimmed : ∃ w', roots w' ∧ within w' ∧ ∃ i' internal,
      ColliderWalk h (fun v => within v ∧ ¬ roots v) w' i' x o internal := by
    rcases collider_last_root_suffix (roots := roots) (ColliderPath.walk path) with whole | suffix
    · exact ⟨w, root, wIn, i, ls, whole⟩
    · exact suffix
  obtain ⟨w', wRoot, w'In, start, inner, walk⟩ := trimmed
  have noA : a ∉ inner := by
    intro member
    obtain ⟨near, prefixWalk⟩ := collider_prefix_at_inner walk member
    have relax := collider_walk_weaken prefixWalk (fun _ hv => hv.1)
    obtain ⟨i', o', prefixInside, path', _, _⟩ := simplify_collider_walk relax wRoot.1
    have aIn : within a := ⟨a, .inl rfl, .refl a⟩
    exact treatment_cannot_augment_to_root order different augmentSep allowed valid wRoot
      (augment_symm ⟨w'In, aIn, i', o', prefixInside, path'⟩)
  have genuine : ColliderWalk h ext w' start x o inner :=
    collider_walk_refines walk (fun v hv prop =>
      ⟨prop.1, prop.2, fun eq => noA (eq ▸ hv)⟩)
  have head : start = true := collider_departure_head genuine (by
    intro v either arrow
    have vAllowed := ancestral_outside_roots_eligible order allowed
      (either.elim id (fun same => same.symm ▸ xOutside))
    exact vAllowed.2 w' wRoot (.tail (.refl w') arrow.1))
  rw [head] at genuine
  cases o with
  | true =>
      exact .inr (.inl ⟨xOutside, w', wRoot,
        reverse_bidirected_collider_walk genuine (fun same => outside (same ▸ wRoot))⟩)
  | false =>
      rcases collider_arrival_tail_parent genuine rfl with direct | ⟨c, cIn, edge, _, subwalk⟩
      · exact .inl ⟨xAllowed, w', wRoot, direct.1⟩
      · have rev := reverse_bidirected_collider_walk subwalk (fun same => cIn.2.1 (same ▸ wRoot))
        exact .inr (.inr ⟨c, ⟨cIn, w', wRoot, rev⟩, edge⟩)

#print axioms ancestral_outside_roots_eligible
#print axioms outcome_boundary_inclusion

end NPAdjustment.ConditionII
