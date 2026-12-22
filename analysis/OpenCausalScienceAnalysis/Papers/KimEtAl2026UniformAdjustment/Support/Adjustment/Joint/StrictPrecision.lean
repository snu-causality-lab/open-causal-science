import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.VarianceComparisons
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.ContrastPenalty

/-!
The strict variance gap for a centered signal carried by every action
with the same nonzero slope under randomized treatment.
-/

namespace NPAdjustment

open scoped BigOperators

theorem shared_signal_precision_gap {Action Stratum : Type*}
    [Fintype Action] [Fintype Stratum]
    (coeff p mc : Action → ℝ) (w signal : Stratum → ℝ)
    (vf : Stratum → Action → ℝ) (slope signalVar center : ℝ)
    (normalized : ∑ d, w d = 1)
    (signalMean : average w signal = 0)
    (squareMean : average w (fun d => signal d ^ 2) = signalVar) :
    let mf := fun d a => mc a + slope * signal d
    let vc := fun a => average w (fun d => vf d a + (mf d a - mc a) ^ 2)
    varianceStratum coeff p mc vc center -
        average w (fun d => varianceStratum coeff p (mf d) (vf d) center) =
      slope ^ 2 * signalVar * contrastPenalty coeff p := by
  dsimp only
  have mean (a : Action) : average w (fun d => mc a + slope * signal d) = mc a := by
    rw [average_add, average_const, average_scale, normalized, signalMean]
    ring
  rw [add_stratum_identity _ _ _ _ _ _ _ _ normalized mean (fun _ => rfl)]
  have scaled (d : Stratum) :
      residual coeff p (fun a => (mc a + slope * signal d - mc a) ^ 2) -
        contrast coeff (fun a => mc a + slope * signal d - mc a) ^ 2 =
      (slope * signal d) ^ 2 * contrastPenalty coeff p := by
    simp only [add_sub_cancel_left]
    unfold residual contrast contrastPenalty
    have hres :
        (∑ a, coeff a ^ 2 * (slope * signal d) ^ 2 / p a) =
          (slope * signal d) ^ 2 * ∑ a, coeff a ^ 2 / p a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hres, ← Finset.sum_mul]
    ring
  conv_lhs =>
    congr
    · rfl
    · ext d
      rw [scaled]
  calc
    _ = average w (fun d => (slope ^ 2 * contrastPenalty coeff p) * signal d ^ 2) := by
      unfold average
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [average_scale, squareMean]; ring

theorem shared_signal_strict_precision {Action Stratum : Type*}
    [Fintype Action] [Nontrivial Action] [Fintype Stratum]
    (coeff mc : Action → ℝ) (nonzero : ∃ a, coeff a ≠ 0) (w signal : Stratum → ℝ)
    (vf : Stratum → Action → ℝ) (slope signalVar center : ℝ)
    (slopeNonzero : slope ≠ 0) (positiveVar : 0 < signalVar)
    (normalized : ∑ d, w d = 1)
    (signalMean : average w signal = 0)
    (squareMean : average w (fun d => signal d ^ 2) = signalVar) :
    ∃ p : Action → ℝ, (∀ a, 0 < p a) ∧ (∑ a, p a = 1) ∧
      let mf := fun d a => mc a + slope * signal d
      let vc := fun a => average w (fun d => vf d a + (mf d a - mc a) ^ 2)
      average w (fun d => varianceStratum coeff p (mf d) (vf d) center) <
        varianceStratum coeff p mc vc center := by
  obtain ⟨p, positive, sumOne, noncancelling⟩ := exists_non_cancelling_treatment_law coeff nonzero
  refine ⟨p, positive, sumOne, ?_⟩
  dsimp only
  apply sub_pos.mp
  rw [shared_signal_precision_gap coeff p mc w signal vf slope signalVar center
    normalized signalMean squareMean]
  exact mul_pos (mul_pos (sq_pos_of_ne_zero slopeNonzero) positiveVar) noncancelling

end NPAdjustment

#print axioms NPAdjustment.shared_signal_precision_gap
#print axioms NPAdjustment.shared_signal_strict_precision
