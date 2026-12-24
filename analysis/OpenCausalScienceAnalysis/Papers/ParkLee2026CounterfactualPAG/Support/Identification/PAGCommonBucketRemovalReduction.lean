import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryTouchingDistrictRemoval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A common numerator can replace the actual touching-district kernel
in an eligible bucket deletion when their ratio does not depend on
the bucket's coordinates. -/

namespace CtfLean.PAGCommonBucketRemovalReduction

open WorldTerms PAGAncestralMarginal PAGKernelNormalization

variable {V : Type} {Value : V → Type} [∀ v, Fintype (Value v)]

/-- This proves the numerical reduction for the manuscript's common
PAG numerator. The hypothesis is precisely independence of its
ratio to the touching-district kernel from the marginalized row. -/
theorem bucket_removal_ratio_is_unchanged_by_row_invariant_factor
    (B : Finset V) (source proposed actual : Valuation Value → ℝ)
    (actualPositive : ∀ row, 0 < actual row) (row : Valuation Value) (positive : 0 < proposed row)
    (invariant : ∀ labels : (x : ↥B) → Value x.val,
      proposed (replaceRetained B row labels) / actual (replaceRetained B row labels) =
        proposed row / actual row) :
    source row / proposed row * marginalOver B proposed row =
      source row / actual row * marginalOver B actual row := by
  classical
  have factored : marginalOver B proposed row = (proposed row / actual row) * marginalOver B actual row := by
    unfold marginalOver
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro labels _
    have equal := (div_eq_iff (ne_of_gt (actualPositive (replaceRetained B row labels)))).mp (invariant labels)
    exact equal
  rw [factored]
  field_simp [ne_of_gt positive,ne_of_gt (actualPositive row)]

#print axioms bucket_removal_ratio_is_unchanged_by_row_invariant_factor

end CtfLean.PAGCommonBucketRemovalReduction
