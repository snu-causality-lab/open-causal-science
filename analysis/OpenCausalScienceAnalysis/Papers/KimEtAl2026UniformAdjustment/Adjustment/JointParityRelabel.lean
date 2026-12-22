import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointFiniteScore

/-! Finite adjustment compares the same cells and scores after a change
of treatment labels or an invertible re-expression of observed covariates. -/

namespace NPAdjustment.JointFiniteProxy

open scoped BigOperators

variable {Ω A B S T : Type*} [Fintype Ω]
variable [DecidableEq A] [DecidableEq B] [DecidableEq S] [DecidableEq T]

theorem cellMass_relabel_action (e : A ≃ B) (mass : Ω → ℝ) (act : Ω → A)
    (cov : Ω → S) (a : A) (s : S) :
    cellMass mass act cov a s = cellMass mass (e ∘ act) cov (e a) s := by
  simp [cellMass, e.injective.eq_iff]

theorem cellMass_same_partition (mass : Ω → ℝ) (act : Ω → A)
    (z : Ω → S) (w : Ω → T) (same : ∀ u v, z u = z v ↔ w u = w v)
    (a : A) (v : Ω) :
    cellMass mass act z a (z v) = cellMass mass act w a (w v) := by
  simp only [cellMass, same]

variable [Fintype A] [Fintype B]

theorem adjustmentVariance_relabel_action (e : A ≃ B) (mass : Ω → ℝ) (act : Ω → A)
    (cov : Ω → S) (coeff : B → ℝ) (y : Ω → ℝ) :
    adjustmentVariance mass act cov (coeff ∘ e) y =
      adjustmentVariance mass (e ∘ act) cov coeff y := by
  have prop (a : A) (s : S) :
      propensity mass act cov a s = propensity mass (e ∘ act) cov (e a) s := by
    unfold propensity
    rw [cellMass_relabel_action e]
  have reg (a : A) (s : S) :
      regression mass act cov y a s = regression mass (e ∘ act) cov y (e a) s := by
    unfold regression
    rw [cellMass_relabel_action e]
    simp only [Function.comp_apply, e.injective.eq_iff]
  have mean (a : A) :
      meanFromRegression mass act cov y a = meanFromRegression mass (e ∘ act) cov y (e a) := by
    simp only [meanFromRegression, reg]
  have score (u : Ω) :
      adjustmentScore mass act cov (coeff ∘ e) y u =
        adjustmentScore mass (e ∘ act) cov coeff y u := by
    unfold adjustmentScore
    refine Fintype.sum_equiv e _ _ (fun a => ?_)
    simp only [Function.comp_apply, prop, reg, mean, e.injective.eq_iff]
  simp only [adjustmentVariance, score]

end NPAdjustment.JointFiniteProxy

#print axioms NPAdjustment.JointFiniteProxy.cellMass_same_partition
#print axioms NPAdjustment.JointFiniteProxy.adjustmentVariance_relabel_action
