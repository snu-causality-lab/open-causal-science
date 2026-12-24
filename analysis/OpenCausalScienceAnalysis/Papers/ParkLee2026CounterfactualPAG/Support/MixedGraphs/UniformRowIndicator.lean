import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ControlledCumulantMap

namespace CtfLean.ControlledCumulantMap

open scoped BigOperators
open LocalResponseTables UniformCenteredBasis

variable {R A K : Type} [Field K] [CharZero K] [Fintype A]
variable [DecidableEq A] [Fintype (R → A)]

/-- A table drawn uniformly from all deterministic functions has a uniform
output in any fixed parent row. Permuting the output alphabet proves
equality of the masses before summing over all outputs. -/
theorem uniform_row_indicator_mean (row : R) (value : A) :
    expectation uniform (fun r : R → A => indicator value (r row)) =
      (1 : K) / (Fintype.card A : K) := by
  classical
  let mean (v : A) : K := expectation uniform (fun r : R → A => indicator v (r row))
  have same (u : A) : mean u = mean value := by
    let e : (R → A) ≃ (R → A) := Equiv.piCongrRight (fun _ => Equiv.swap u value)
    unfold mean expectation
    apply Finset.sum_equiv e
    · intro table
      simp
    · intro table _
      have iff_same : Equiv.swap u value (table row) = value ↔ table row = u := by
        constructor
        · intro h
          apply (Equiv.swap u value).injective
          rw [h, Equiv.swap_apply_left]
        · intro h
          rw [h, Equiv.swap_apply_left]
      change uniform table * indicator u (table row) =
        uniform (e table) * indicator value (Equiv.swap u value (table row))
      simp only [uniform, indicator, iff_same]
  have sumMean : ∑ u, mean u = 1 := by
    unfold mean expectation
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, indicator, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
    exact uniform_total (fun _ : R => value)
  have total : (Fintype.card A : K) * mean value = 1 := by
    simpa only [same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using sumMean
  change mean value = _
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨value⟩).ne')).mpr
  simpa only [mul_comm (mean value)] using total

theorem centered_row_indicator_expansion [DecidableEq (R → A)]
    (reference : A) (row : R) (value : A) (table : R → A) :
    (indicator value (table row) : K) - 1 / (Fintype.card A : K) =
      ∑ i : Index R reference, rowCoefficient reference row value i *
        UniformCenteredBasis.primal (fun _ : R => reference) i table := by
  rw [row_indicator_expansion reference row value table, uniform_row_indicator_mean]
  rw [add_comm (1 / (Fintype.card A : K)), add_sub_cancel_right]

#print axioms uniform_row_indicator_mean
#print axioms centered_row_indicator_expansion

end CtfLean.ControlledCumulantMap
