import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointPropensity

/-! An independent outcome can use any finite real coding with positive
variance. Its adjustment variance is the fair binary witness scaled by
four times its outcome variance. -/

namespace NPAdjustment.JointPropensity

open scoped BigOperators

variable {Action Outcome : Type*} [Fintype Action] [Fintype Outcome]

def outcomeVar (w y : Outcome → ℝ) : ℝ := average w (fun b => (y b - average w y) ^ 2)

theorem outcomeVar_positive (w y : Outcome → ℝ) (positive : ∀ b, 0 < w b)
    (nonconstant : ∃ b c, y b ≠ y c) : 0 < outcomeVar w y := by
  obtain ⟨b, c, hbc⟩ := nonconstant
  have varies : ∃ a, y a ≠ average w y := by
    by_cases h : y b = average w y
    · exact ⟨c, fun d => hbc (h.trans d.symm)⟩
    · exact ⟨b, h⟩
  obtain ⟨a, ha⟩ := varies
  unfold outcomeVar average
  apply Finset.sum_pos'
  · exact fun b _ => mul_nonneg (positive b).le (sq_nonneg _)
  · exact ⟨a, Finset.mem_univ a, mul_pos (positive a) (sq_pos_of_ne_zero (sub_ne_zero.mpr ha))⟩

noncomputable def independentSquare (coeff propensity : Action → ℝ) (w y : Outcome → ℝ) : ℝ :=
  let m : Action → ℝ := fun _ => average w y
  let center := contrast coeff m
  average propensity (fun a => average w (fun b =>
    (influenceAt coeff propensity m (fun _ => y) center a b) ^ 2))

theorem independentSquare_scale (coeff propensity : Action → ℝ) (w y : Outcome → ℝ)
    (hp : ∀ a, 0 < propensity a) (total : ∑ a, propensity a = 1) (outcomeTotal : ∑ b, w b = 1) :
    independentSquare coeff propensity w y =
      (4 * outcomeVar w y) * TreatmentTable.influenceSquare coeff propensity := by
  unfold independentSquare
  dsimp only
  rw [influence_stratum_square coeff propensity _ (fun _ => outcomeVar w y) (fun _ => w) (fun _ => y) _
    hp total (fun _ => outcomeTotal) (fun _ => rfl) (fun _ => rfl)]
  rw [TreatmentTable.influenceSquare_eq coeff propensity hp total]
  simp only [varianceStratum, sub_self, zero_pow (by decide : (2 : Nat) ≠ 0), add_zero, residual, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

namespace TreatmentTable

variable {Z Extra : Type*} [Fintype Z] [Fintype Extra]
variable (law : TreatmentTable Z Extra Action)

noncomputable def independentCoarseVariance (coeff : Action → ℝ) (w y : Outcome → ℝ) : ℝ :=
  average law.coarseMass (fun z => independentSquare coeff (law.coarsePropensity z) w y)

noncomputable def independentFineVariance (coeff : Action → ℝ) (w y : Outcome → ℝ) : ℝ :=
  average law.coarseMass (fun z =>
    average (law.addedGiven z) (fun d => independentSquare coeff (law.finePropensity z d) w y))

variable [Nonempty Extra] [Nonempty Action]

theorem strict_propensity_defeat_independent_outcome (coeff : Action → ℝ) (q y : Outcome → ℝ)
    (outcomeTotal : ∑ b, q b = 1) (outcomePositive : 0 < outcomeVar q y)
    (z : Z) (d : Extra) (a : Action) (weight : coeff a ≠ 0)
    (varies : law.finePropensity z d a ≠ law.coarsePropensity z a) :
    law.independentCoarseVariance coeff q y < law.independentFineVariance coeff q y := by
  have coarse : law.independentCoarseVariance coeff q y =
      (4 * outcomeVar q y) * law.coarseVariance coeff := by
    unfold independentCoarseVariance coarseVariance
    simp_rw [fun u => independentSquare_scale coeff (law.coarsePropensity u) q y
      (law.coarsePropensity_pos u) (law.coarsePropensity_total u) outcomeTotal]
    exact average_scale _ _ _
  have fine : law.independentFineVariance coeff q y =
      (4 * outcomeVar q y) * law.fineVariance coeff := by
    unfold independentFineVariance fineVariance
    have inner (u : Z) :
        average (law.addedGiven u) (fun j => independentSquare coeff (law.finePropensity u j) q y) =
          (4 * outcomeVar q y) *
            average (law.addedGiven u) (fun j => influenceSquare coeff (law.finePropensity u j)) := by
      simp_rw [fun j => independentSquare_scale coeff (law.finePropensity u j) q y
        (law.finePropensity_pos u j) (law.finePropensity_total u j) outcomeTotal]
      exact average_scale _ _ _
    simp_rw [inner]
    exact average_scale _ _ _
  rw [coarse, fine]
  exact mul_lt_mul_of_pos_left (law.strict_propensity_defeat coeff z d a weight varies)
    (mul_pos (by norm_num) outcomePositive)

end TreatmentTable
end NPAdjustment.JointPropensity

#print axioms NPAdjustment.JointPropensity.outcomeVar_positive
#print axioms NPAdjustment.JointPropensity.TreatmentTable.strict_propensity_defeat_independent_outcome
