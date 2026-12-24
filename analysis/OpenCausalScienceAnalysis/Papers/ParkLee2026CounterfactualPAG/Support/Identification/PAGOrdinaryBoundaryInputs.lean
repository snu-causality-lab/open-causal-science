import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGParallelTreatmentBucket
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGParallelExactPossibleSupport

/-! Step 2 supplies the exact boundary of the ordinary call
`IDP(V \\ T, T)` in the parallel theorem. -/

namespace CtfLean.PAGOrdinaryBoundaryInputs

open BowDownward WorldTerms PAGRootedCompletion PAGVisibleColliderTransfer
open PAGStandardAugmentation PAGParallelAncestry PAGParallelOrientedRows
open PAGParallelTreatmentBucket PAGParallelExactPossibleSupport
open PAGParallelContextEvent PAGParallelSharedBlocks

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}

/-- For the intervention on the entire complement, this also means that
every proper possibly directed path from the intervention set to the
outcome set starts with a visible edge (IDP's Condition 1). -/
structure WholeVisibleBoundary (reference : Diagram V) (bucket : V → Bucket) (target : V → Prop) : Prop where
  wholeBucket : ∀ x y, target x → bucket x = bucket y → target y
  visibleIncoming : ∀ p x, ¬ target p → target x →
    possibleParent reference p x → InvariantVisibility reference p x

/-- The target is closed under all possible parents except the deleted
treatment, which is the only potential source of a crossing edge. -/
theorem exact_target_incoming_is_treatment {treatment outcome : V} {target : V → Prop}
    (exactTarget : ∀ x, target x ↔ ReachWithin (possibleParent reference) (· ≠ treatment) x outcome)
    {p x : V} (outside : ¬ target p) (inside : target x) (edge : possibleParent reference p x) :
    p = treatment := by
  classical
  by_contra different
  have reaches := (exactTarget x).mp inside
  have start : ReachWithin (possibleParent reference) (· ≠ treatment) p p := .refl different
  exact outside ((exactTarget p).mpr ((start.tail edge reaches.1).trans reaches))

theorem visible_treatment_inputs_give_whole_visible_boundary
    (membership : BucketMarks reference bucket)
    (connected : BucketConnected bucket (possibleParent reference))
    (retained : Finset V) (treatment outcome : V)
    (exactTarget : ∀ x, x ∈ retained ↔ ReachWithin (possibleParent reference) (· ≠ treatment) x outcome)
    (visible : ∀ x ∈ retained, possibleParent reference treatment x → InvariantVisibility reference treatment x) :
    WholeVisibleBoundary reference bucket (· ∈ retained) := by
  refine ⟨?_, ?_⟩
  · intro x y present same
    have excludes := visible_input_test_excludes_treatment_bucket
      membership connected retained treatment outcome exactTarget visible x present
    have inside := connected y x same.symm
    have untreated (v : V) (inBucket : bucket v = bucket y) : v ≠ treatment := by
      intro equal
      exact excludes (same.trans (inBucket.symm.trans (congrArg bucket equal)))
    exact (exactTarget y).mpr ((inside.weaken untreated).trans ((exactTarget x).mp present))
  · intro p x outside inside edge
    have equal : p = treatment := exact_target_incoming_is_treatment exactTarget outside inside edge
    subst p
    exact visible x inside edge

variable [DecidableEq V] {Value : V → Type} {k : Nat} {B : V → Type}

/-- The checked retained-copy quotient supplies the exact target needed
by the ordinary-call boundary argument. -/
theorem actual_parallel_target_has_whole_visible_boundary (query : ParallelQuery Value k)
    (membership : BucketMarks reference bucket)
    (connected : BucketConnected bucket (possibleParent reference))
    (blocks : Blocks query.plan B) (stable : StableSignatures blocks (possibleParent reference))
    (retained : Finset V) (representatives : RetainedRepresentatives query blocks (possibleParent reference) retained)
    (visible : ∀ x ∈ retained, possibleParent reference query.treatment x →
      InvariantVisibility reference query.treatment x) :
    WholeVisibleBoundary reference bucket (· ∈ retained) :=
  visible_treatment_inputs_give_whole_visible_boundary membership connected retained query.treatment query.outcome
    (retained_set_is_treatment_deleted_ancestry query blocks (possibleParent reference) stable retained representatives)
    visible

#print axioms exact_target_incoming_is_treatment
#print axioms visible_treatment_inputs_give_whole_visible_boundary
#print axioms actual_parallel_target_has_whole_visible_boundary

end CtfLean.PAGOrdinaryBoundaryInputs
