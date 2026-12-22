import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.SufficiencySets

/-!
# Deriving the middle deletion in the NP sufficiency proof

The outcome component cannot contain an omitted Runge vertex. If an
outcome-boundary path reached a collider outside the Runge construction,
its first such vertex would provide a Condition I witness. The enclosed
prefix is genuinely bidirected; its internal colliders are already
adjusted for, and its eligible endpoint is already in the ancestral
graph, so adjoining it preserves validity.
-/

namespace NPAdjustment.ConditionII

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open NPAdjustment.HiddenTerminalCuts

variable {V : Type} {g : Diagram V} {a y : V}

def ExcludedBoundary (g : Diagram V) (a y n : V) : Prop :=
  Eligible g a y n ∧ ¬ Runge g a y n ∧
    ∃ p, (CausalRoot g a y p ∨ RungeColliders g a y p) ∧ markedEdge g p true n true

/-- No excluded boundary vertex and its included collider chain can be
contained together in a valid set. The marked path is oriented W to N. -/
def ConditionI (g : Diagram V) (a y : V) : Prop :=
  ¬ ∃ (n w : V) (inside : List V) (z : V → Prop),
    ExcludedBoundary g a y n ∧ CausalRoot g a y w ∧
    ColliderPath g (RungeColliders g a y) w true n true inside ∧
    (∀ v, z v → Eligible g a y v) ∧
    MSeparated (backdoor g a (CausalRoot g a y)) z a y ∧
    z n ∧ (∀ v ∈ inside, z v)

theorem collider_walk_from_backdoor {roots ok : V → Prop} {s t : V} {i o : Bool}
    {inside : List V} (path : ColliderWalk (backdoor g a roots) ok s i t o inside) :
    ColliderWalk g ok s i t o inside := by
  induction path with
  | single e => exact .single (marked_from_backdoor e)
  | prepend e here _ ih => exact .prepend (marked_from_backdoor e) here ih

theorem collider_internal_membership {within : V → Prop} {s t v : V}
    {i o : Bool} {inner : List V} (path : ColliderPath g within s i t o inner)
    (member : v ∈ inner) : within v := by
  induction path with
  | single _ _ => exact (List.not_mem_nil member).elim
  | prepend _ _ _ _ here _ ih =>
      rcases List.mem_cons.mp member with rfl | rest
      · exact here
      · exact ih rest

/-- Stop immediately on the first vertex outside C along a bidirected
walk. The predecessor is either the start or another member of C. -/
theorem first_omitted_collider {within included : V → Prop} {s t : V}
    {i o : Bool} {inside : List V}
    (walk : ColliderWalk g within s i t o inside)
    (startHead : i = true) (endHead : o = true)
    (outside : ¬ included t) (endIn : within t) :
    ∃ n, within n ∧ ¬ included n ∧
      (∃ p, (p = s ∨ included p) ∧ markedEdge g p true n true) ∧
      ∃ inner, ColliderWalk g (fun v => within v ∧ included v) s true n true inner := by
  induction walk with
  | single e =>
      rw [startHead, endHead] at e
      exact ⟨_, endIn, outside, ⟨_, .inl rfl, e⟩, [], .single e⟩
  | @prepend prev head next target last middle edge here rest ih =>
      rw [startHead] at edge
      by_cases good : included next
      · obtain ⟨n, inRange, nOutside, ⟨p, fromNext, mark⟩, tailInside, tailWalk⟩ :=
          ih rfl endHead outside endIn
        have pIn : included p := fromNext.elim (fun eq => eq.symm ▸ good) id
        exact ⟨n, inRange, nOutside, ⟨p, .inr pIn, mark⟩, _ :: tailInside,
          .prepend edge ⟨here, good⟩ tailWalk⟩
      · exact ⟨next, here, good, ⟨_, .inl rfl, edge⟩, [], .single edge⟩

/-- A Condition I witness would result from any boundary collider not
in the Runge collider set. Uses the full ancestral witness prefix, not
an assumption of middle-deletion separation. -/
theorem condition_i_includes_outcome_boundary_colliders {rank : V → Nat} (ordering : Ranking g rank)
    (different : a ≠ y) (causal : Ancestor g.directed a y) (conditionI : ConditionI g a y)
    {z : V → Prop} (zAllowed : ∀ x, z x → Eligible g a y x)
    (zValid : MSeparated (backdoor g a (CausalRoot g a y)) z a y)
    {c : V} (atBoundary : BoundaryColliders (backdoor g a (CausalRoot g a y))
      (AncestorClosure (backdoor g a (CausalRoot g a y)) a y (Enlarged g a y z))
      (CausalRoot g a y) a c) : RungeColliders g a y c := by
  apply Classical.byContradiction
  intro missing
  let h := backdoor g a (CausalRoot g a y)
  let plus := Enlarged g a y z
  let within := AncestorClosure h a y plus
  let outside := OutcomeOutside within (CausalRoot g a y) a
  let coll := RungeColliders g a y
  have plusAllowed := enlarged_eligible ordering zAllowed
  have plusValid := enlarged_backdoor_valid ordering different causal zAllowed zValid
  obtain ⟨cOutside, w, wRoot, _, defining⟩ := atBoundary
  have reversed := (ColliderPath.walk defining).reverse
  obtain ⟨n, nOutside, nNotColl, ⟨p, prior, prevEdge⟩, inner, stopped⟩ :=
    first_omitted_collider (included := coll) reversed rfl rfl missing cOutside
  have nAllowed := ancestral_outside_roots_eligible ordering plusAllowed nOutside
  have wNeN : w ≠ n := fun eq => nOutside.2.1 (eq ▸ wRoot)
  have nNotRunge : ¬ Runge g a y n := by
    intro has
    have eligible := runge_member_is_collider_eligible ordering has
    have walkOriginal := collider_walk_from_backdoor stopped
    have strengthened := collider_walk_weaken walkOriginal
      (fun _ member => show EligibleCollider g a y _ from member.2.1)
    exact nNotColl ⟨eligible, w, wRoot, reverse_bidirected_collider_walk strengthened wNeN⟩
  have nExcluded : ExcludedBoundary g a y n :=
    ⟨nAllowed, nNotRunge, p, prior.elim (fun eq => .inl (eq.symm ▸ wRoot)) Or.inr,
      marked_from_backdoor prevEdge⟩
  have wIn : within w := ancestral_in_backdoor_closure (.inr wRoot.2.2)
  have wNotPlus : ¬ plus w := fun member => (plusAllowed w member).2 w wRoot (.refl w)
  have connectsW : Reach (avoiding (augment h within) plus) y w :=
    (root_reaches_outcome_avoiding_core ordering (fun v hv => (plusAllowed v hv).2) wRoot).reverse
  have enriched : ColliderWalk h (fun v => coll v ∧ plus v) w true n true inner := by
    apply collider_walk_refines stopped
    intro v hv member
    refine ⟨member.2, ?_⟩
    apply Classical.byContradiction
    intro notPlus
    obtain ⟨near, nearWalk⟩ := collider_prefix_at_inner stopped hv
    have ready : ColliderWalk h within w true v true near :=
      collider_walk_weaken nearWalk (fun _ localMember => localMember.1.1)
    have neq : w ≠ v := fun isSame => member.1.2.1 (isSame ▸ wRoot)
    obtain ⟨i, o, inside, path, _, _⟩ := simplify_collider_walk ready neq
    have aug : augment h within w v := ⟨wIn, member.1.1, i, o, inside, path⟩
    have reachable : Reach (avoiding (augment h within) plus) y v :=
      .step connectsW (.inl ⟨wNotPlus, notPlus, aug⟩)
    exact omitted_runge_outside_outcome_component ordering different causal zAllowed zValid
      (.inr (.inl member.2)) notPlus reachable
  let extended := Union plus (One n)
  have extendedValid := add_within_valid ordering different causal plusAllowed plusValid
    nAllowed nOutside.1
  have extendedAllowed : ∀ v, extended v → Eligible g a y v := by
    intro v own
    rcases own with old | new
    · exact plusAllowed v old
    · change v = n at new
      exact new.symm ▸ nAllowed
  obtain ⟨i, o, retained, simple, first, last⟩ :=
    simplify_collider_walk (collider_walk_from_backdoor enriched) wNeN
  rw [first rfl, last rfl] at simple
  exact conditionI ⟨n, w, retained, extended, nExcluded, wRoot,
    collider_weaken simple (fun _ hv => hv.1), extendedAllowed, extendedValid,
    .inr rfl, fun _ rv => .inl (collider_internal_membership simple rv).2⟩

/-- The middle deletion's outcome separation is derived on the actual
projected graph. The only graph inputs here are the ranked ADMG, a causal
route, a valid starting adjustment set, and the original Condition I. -/
theorem middle_deletion_separation {rank : V → Nat} (ordering : Ranking g rank)
    (different : a ≠ y) (causal : Ancestor g.directed a y) (conditionI : ConditionI g a y)
    {z : V → Prop} (zAllowed : ∀ x, z x → Eligible g a y x)
    (zValid : MSeparated (backdoor g a (CausalRoot g a y)) z a y) :
    SetSeparated g y (Removed g a y z) (GivenTreatment a (Shared g a y z)) := by
  let h := backdoor g a (CausalRoot g a y)
  let plus := Enlarged g a y z
  let within := AncestorClosure h a y plus
  let share := Shared g a y z
  let middle := GivenTreatment a share
  have augSep := augmented_characterization h
  have plusAllowed := enlarged_eligible ordering zAllowed
  have plusValid := enlarged_backdoor_valid ordering different causal zAllowed zValid
  have boundaryShared : ∀ (w q : V), CausalRoot g a y w → ¬ CausalRoot g a y q →
      augment h within w q → share q := by
    intro w q root outside edge
    have inRunge : Runge g a y q := by
      have classification := outcome_boundary_inclusion ordering different augSep plusAllowed plusValid
        root outside edge
      rcases classification with parent | collider | ⟨child, collider, arrow⟩
      · exact .inl parent
      · exact .inr (.inl (condition_i_includes_outcome_boundary_colliders ordering different causal
          conditionI zAllowed zValid collider))
      · exact .inr (.inr ⟨child, condition_i_includes_outcome_boundary_colliders ordering different causal
          conditionI zAllowed zValid collider, arrow.1⟩)
    refine ⟨inRunge, ?_⟩
    apply Classical.byContradiction
    intro omitted
    have reachesRoot := (root_reaches_outcome_avoiding_core ordering
      (fun v hv => (plusAllowed v hv).2) root).reverse
    have rootNotPlus : ¬ plus w := fun h => (plusAllowed w h).2 w root (.refl w)
    have reachable : Reach (avoiding (augment h within) plus) y q :=
      .step reachesRoot (.inl ⟨rootNotPlus, omitted, edge⟩)
    exact omitted_runge_outside_outcome_component ordering different causal zAllowed zValid
      inRunge omitted reachable
  intro q inRemove linked
  have qEligible := zAllowed q inRemove.1
  have yRoot := y_in_causal_roots different causal
  have qNotY : y ≠ q := fun eq => qEligible.2 y yRoot (eq ▸ Ancestor.refl y)
  have yNotMiddle : ¬ middle y := by
    intro cond
    rcases cond with eq | inShare
    · exact different eq.symm
    · exact (plusAllowed y inShare.2).2 y yRoot (.refl y)
  have qNotMiddle : ¬ middle q := by
    intro cond
    rcases cond with eq | inShare
    · exact qEligible.1 eq
    · exact inRemove.2 inShare.1
  have linkedH := (mconnected_conditioned_treatment_iff_backdoor
    (fun v hv => (plusAllowed v hv.2).2) different.symm qEligible.1).mp linked
  have small := (augSep y q middle qNotY yNotMiddle qNotMiddle).mp linkedH
  have withinLifts : Subset (AncestorClosure h y q middle) within := by
    apply ancestor_closure_lift
    intro v source
    rcases source with atY | atQ | atA | isShared
    · exact ⟨v, .inr (.inl atY), .refl v⟩
    · exact ⟨v, .inr (.inr (.inl (atQ.symm ▸ inRemove.1))), .refl v⟩
    · exact ⟨v, .inl atA, .refl v⟩
    · exact ⟨v, .inr (.inr isShared.2), .refl v⟩
  have large := reach_in_larger_ancestor_graph withinLifts small
  have cannotLeave : ∀ {v}, Reach (avoiding (augment h within) middle) y v →
      CausalRoot g a y v := by
    intro v reaches
    induction reaches with
    | refl => exact yRoot
    | @step before after _ direction ih =>
        by_cases afterRoot : CausalRoot g a y after
        · exact afterRoot
        · have stepForward : avoiding (augment h within) middle before after := by
            rcases direction with fwd | rev
            · exact fwd
            · exact ⟨rev.2.1, rev.1, augment_symm rev.2.2⟩
          exact (stepForward.2.1 (.inr (boundaryShared before after ih afterRoot stepForward.2.2))).elim
  exact qEligible.2 q (cannotLeave large) (.refl q)

#print axioms condition_i_includes_outcome_boundary_colliders
#print axioms middle_deletion_separation

end NPAdjustment.ConditionII
