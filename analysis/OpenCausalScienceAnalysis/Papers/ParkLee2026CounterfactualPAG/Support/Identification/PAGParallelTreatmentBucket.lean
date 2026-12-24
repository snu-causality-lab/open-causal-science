import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPrefixPc

/-! After testing visibility of every retained treatment input, the
treated variable's original circle bucket contains no retained output. -/

namespace CtfLean.PAGParallelTreatmentBucket

open BowDownward PAGRootedCompletion PAGVisibleColliderTransfer
open PAGStandardAugmentation PAGParallelAncestry PAGParallelOrientedRows IntrinsicSinks

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}

private theorem last_exit_from_treatment {possible : V → V → Prop} {treatment x : V}
    (within : ReachWithin possible (fun v => bucket v = bucket treatment) treatment x) (other : x ≠ treatment) :
    ∃ child, possible treatment child ∧ bucket child = bucket treatment ∧
      ReachWithin possible (· ≠ treatment) child x := by
  classical
  obtain ⟨_, route⟩ := within
  induction route with
  | refl => exact (other rfl).elim
  | @tail before finished prior step ih =>
    by_cases reset : before = treatment
    · exact ⟨finished, reset ▸ step.1, step.2, ReachWithin.refl other⟩
    · obtain ⟨child, edge, same, suffix⟩ := ih reset
      exact ⟨child, edge, same, suffix.tail step.1 other⟩

/-- Step 2 rules out any cut of the treatment bucket without a separate
graphical test. The output set is exactly possible ancestry after deleting treatment. -/
theorem visible_input_test_excludes_treatment_bucket
    (membership : BucketMarks reference bucket)
    (connected : BucketConnected bucket (possibleParent reference))
    (retained : Finset V) (treatment outcome : V)
    (retainedIff : ∀ x, x ∈ retained ↔
      ReachWithin (possibleParent reference) (· ≠ treatment) x outcome)
    (visible : ∀ x ∈ retained, possibleParent reference treatment x →
      InvariantVisibility reference treatment x) :
    ∀ x ∈ retained, bucket x ≠ bucket treatment := by
  intro x kept same
  have active := (retainedIff x).mp kept
  obtain ⟨child, edge, sameBucket, suffix⟩ :=
    last_exit_from_treatment (connected treatment x same.symm) active.1
  have childKept := (retainedIff child).mpr (suffix.trans active)
  exact internal_possible_parent_is_invisible membership treatment child sameBucket.symm edge
    (visible child childKept edge)

#print axioms visible_input_test_excludes_treatment_bucket

end CtfLean.PAGParallelTreatmentBucket
