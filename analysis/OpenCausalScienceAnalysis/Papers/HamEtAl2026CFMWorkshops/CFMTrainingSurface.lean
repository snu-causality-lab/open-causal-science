module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Training-query support for causal predictive laws

Ham et al., FMSD §2 and SPIGM §§3–4, ICML 2026 Workshops.
Primary PDFs: <https://openreview.net/pdf?id=ULoLF1aOo1> and
<https://openreview.net/pdf?id=HZ2mgJ8OJs>.

With expected KL equal to zero, the target law is recovered almost everywhere
under the training query measure. The finite specialization uses strictly
positive outcome laws. A query index may include the dataset and the requested
treatment and features. Under zero risk, the predictor recovers its target
law at each query with positive weight. The objective permits any law at a
zero-weight query when predictors are unrestricted functions.
If several latent environments share one visible query and require distinct
target laws, their positive-weight expected KL cannot be zero for a shared
prediction. The zero-risk assumption is a realizability condition on the
training setup.
-/

@[expose] public section

open MeasureTheory InformationTheory
open scoped BigOperators ENNReal

namespace OpenCausalScienceAnalysis.Papers.HamEtAl2026CFMWorkshops.CFMTrainingSurface

/-- A zero expected KL objective recovers the target for almost every
training input. The input measure can include the draw of the SCM and data. -/
theorem trainingKL_lintegral_eq_zero_iff {Query Outcome : Type*}
    [MeasurableSpace Query] [MeasurableSpace Outcome] (training : Measure Query)
    (target predict : Query → Measure Outcome)
    (hTarget : ∀ q, IsProbabilityMeasure (target q))
    (hPredict : ∀ q, IsProbabilityMeasure (predict q))
    (hMeasurable : AEMeasurable (fun q => klDiv (target q) (predict q)) training) :
    (∫⁻ q, klDiv (target q) (predict q) ∂training) = 0 ↔
      ∀ᵐ q ∂training, target q = predict q := by
  rw [lintegral_eq_zero_iff' hMeasurable]
  constructor
  · intro h
    filter_upwards [h] with q zero
    let := hTarget q
    let := hPredict q
    exact klDiv_eq_zero_iff.mp zero
  · intro h
    filter_upwards [h] with q equal
    simp [equal]

structure PositiveLaw (Outcome : Type) [Fintype Outcome] where
  mass : Outcome → ℝ
  positive : ∀ x, 0 < mass x
  sum_eq_one : ∑ x, mass x = 1

variable {Outcome : Type} [Fintype Outcome]

theorem PositiveLaw.eq_of_mass (p q : PositiveLaw Outcome) (equal : p.mass = q.mass) : p = q := by
  cases p
  cases q
  cases equal
  rfl

noncomputable def expectedLogLikelihood (p q : PositiveLaw Outcome) : ℝ :=
  ∑ x, p.mass x * Real.log (q.mass x)

noncomputable def kl (p q : PositiveLaw Outcome) : ℝ :=
  ∑ x, p.mass x * (Real.log (p.mass x) - Real.log (q.mass x))

theorem kl_eq_log_likelihood_gap (p q : PositiveLaw Outcome) :
    kl p q = expectedLogLikelihood p p - expectedLogLikelihood p q := by
  simp only [kl, expectedLogLikelihood, mul_sub, Finset.sum_sub_distrib]

private theorem strict_log_term_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (different : a ≠ b) :
    a - b < a * (Real.log a - Real.log b) := by
  have ratioNe : b / a ≠ 1 := by
    intro equal
    exact different (by simpa using ((div_eq_iff ha.ne').mp equal).symm)
  have h := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hb ha) ratioNe) ha
  have scaled : a * (b / a - 1) = b - a := by
    rw [mul_sub, mul_one, mul_comm a (b / a), div_mul_cancel₀ _ ha.ne']
  rw [Real.log_div hb.ne' ha.ne', scaled] at h
  nlinarith

private theorem log_term_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a - b ≤ a * (Real.log a - Real.log b) := by
  by_cases equal : a = b
  · simp [equal]
  · exact (strict_log_term_bound ha hb equal).le

theorem kl_nonneg (p q : PositiveLaw Outcome) : 0 ≤ kl p q := by
  have total : (∑ x, (p.mass x - q.mass x)) = 0 := by
    rw [Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, sub_self]
  rw [← total]
  exact Finset.sum_le_sum (fun x _ => log_term_bound (p.positive x) (q.positive x))

theorem kl_pos_of_ne (p q : PositiveLaw Outcome) (different : p ≠ q) : 0 < kl p q := by
  classical
  have someDifference : ∃ x, p.mass x ≠ q.mass x := by
    by_contra none
    push Not at none
    exact different (p.eq_of_mass q (funext none))
  obtain ⟨x, h⟩ := someDifference
  have strictTotal : (∑ x, (p.mass x - q.mass x)) < kl p q :=
    Finset.sum_lt_sum (fun y _ => log_term_bound (p.positive y) (q.positive y))
      ⟨x, Finset.mem_univ x, strict_log_term_bound (p.positive x) (q.positive x) h⟩
  rwa [Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, sub_self] at strictTotal

@[simp] theorem kl_self (p : PositiveLaw Outcome) : kl p p = 0 := by simp [kl]

theorem kl_eq_zero_iff (p q : PositiveLaw Outcome) : kl p q = 0 ↔ p = q := by
  constructor
  · intro zero
    by_contra different
    exact (ne_of_gt (kl_pos_of_ne p q different)) zero
  · rintro rfl
    exact kl_self p

section Training

variable {Query : Type} [Fintype Query]

noncomputable def trainingKL (weight : Query → ℝ) (target predict : Query → PositiveLaw Outcome) : ℝ :=
  ∑ q, weight q * kl (target q) (predict q)

theorem trainingKL_nonneg (weight : Query → ℝ) (target predict : Query → PositiveLaw Outcome)
    (nonnegative : ∀ q, 0 ≤ weight q) : 0 ≤ trainingKL weight target predict :=
  Finset.sum_nonneg (fun q _ => mul_nonneg (nonnegative q) (kl_nonneg (target q) (predict q)))

theorem trainingKL_eq_zero_iff (weight : Query → ℝ) (target predict : Query → PositiveLaw Outcome)
    (nonnegative : ∀ q, 0 ≤ weight q) :
    trainingKL weight target predict = 0 ↔ ∀ q, 0 < weight q → target q = predict q := by
  unfold trainingKL
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun q _ => mul_nonneg (nonnegative q) (kl_nonneg (target q) (predict q)))]
  constructor
  · intro h q positive
    have term := h q (Finset.mem_univ q)
    exact (kl_eq_zero_iff _ _).mp ((mul_eq_zero.mp term).resolve_left positive.ne')
  · intro h q _
    rcases (nonnegative q).eq_or_lt with zero | positive
    · simp [← zero]
    · simp [h q positive]

/-- An unrestricted predictor can attain zero loss with any prescribed
prediction at a query of zero training weight. -/
theorem exists_zero_loss_with_off_surface_prediction [DecidableEq Query]
    (weight : Query → ℝ) (target : Query → PositiveLaw Outcome) (nonnegative : ∀ q, 0 ≤ weight q)
    (q : Query) (offSurface : weight q = 0) (chosen : PositiveLaw Outcome) :
    ∃ predict, trainingKL weight target predict = 0 ∧ predict q = chosen := by
  let predict := Function.update target q chosen
  refine ⟨predict, (trainingKL_eq_zero_iff weight target predict nonnegative).mpr ?_,
    Function.update_self q chosen target⟩
  intro query positive
  have other : query ≠ q := by
    rintro rfl
    exact positive.ne' offSurface
  exact (Function.update_of_ne other chosen target).symm

/-- Distinct SCM-specific targets with positive weights for a shared
observable input preclude zero risk for any common predictive law. -/
theorem shared_prediction_has_positive_risk (weight : Query → ℝ)
    (target : Query → PositiveLaw Outcome) (prediction : PositiveLaw Outcome)
    (nonnegative : ∀ q, 0 ≤ weight q) {a b : Query}
    (aPositive : 0 < weight a) (bPositive : 0 < weight b) (different : target a ≠ target b) :
    0 < trainingKL weight target (fun _ => prediction) := by
  refine lt_of_le_of_ne (trainingKL_nonneg weight target _ nonnegative) ?_
  intro zero
  have trained := (trainingKL_eq_zero_iff weight target _ nonnegative).mp zero.symm
  exact different ((trained a aPositive).trans (trained b bPositive).symm)

end Training

section SharedPrediction

variable {Environment : Type} [Fintype Environment] [Nonempty Environment]

noncomputable def pooledTarget (weights : PositiveLaw Environment)
    (target : Environment → PositiveLaw Outcome) : PositiveLaw Outcome where
  mass y := ∑ e, weights.mass e * (target e).mass y
  positive y := Finset.sum_pos
    (fun e _ => mul_pos (weights.positive e) ((target e).positive y)) Finset.univ_nonempty
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, PositiveLaw.sum_eq_one, mul_one]
    exact weights.sum_eq_one

private theorem weighted_log_likelihood (weights : PositiveLaw Environment)
    (target : Environment → PositiveLaw Outcome) (predict : PositiveLaw Outcome) :
    (∑ e, weights.mass e * expectedLogLikelihood (target e) predict) =
      expectedLogLikelihood (pooledTarget weights target) predict := by
  simp only [expectedLogLikelihood, pooledTarget]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]

/-- For a fixed visible query, the mixture of its SCM-specific target laws
uniquely minimizes the finite expected KL. The remaining divergence is
the risk at that mixture. -/
theorem shared_prediction_risk_split (weights : PositiveLaw Environment)
    (target : Environment → PositiveLaw Outcome) (predict : PositiveLaw Outcome) :
    trainingKL weights.mass target (fun _ => predict) =
      trainingKL weights.mass target (fun _ => pooledTarget weights target) +
        kl (pooledTarget weights target) predict := by
  unfold trainingKL
  simp_rw [kl_eq_log_likelihood_gap, mul_sub, Finset.sum_sub_distrib,
    weighted_log_likelihood weights target]
  ring

theorem pooledTarget_unique_optimum (weights : PositiveLaw Environment)
    (target : Environment → PositiveLaw Outcome) (predict : PositiveLaw Outcome) :
    trainingKL weights.mass target (fun _ => predict) ≤
      trainingKL weights.mass target (fun _ => pooledTarget weights target) ↔
        predict = pooledTarget weights target := by
  rw [shared_prediction_risk_split]
  constructor
  · intro h
    apply Eq.symm
    apply (kl_eq_zero_iff _ _).mp
    have nonnegative := kl_nonneg (pooledTarget weights target) predict
    linarith
  · rintro rfl
    simp

end SharedPrediction

section ObservationalExample

/-!
The two finite SCMs below have pointwise equal observational samples.
In the first SCM the outcome depends on treatment. In the second SCM it
depends on the common exogenous cause. One quarter of the independent noise
values flip the outcome, so both intervention targets are strictly positive.
-/

abbrev World := Bool × Fin 4

def interventionalOutcome (causalModel treatment : Bool) (world : World) : Bool :=
  xor (if causalModel then treatment else world.1) (world.2 == 0)

def observationalRecord (causalModel : Bool) (world : World) : Bool × Bool :=
  (world.1, interventionalOutcome causalModel world.1 world)

theorem same_observational_record (world : World) :
    observationalRecord true world = observationalRecord false world := rfl

def interventionCount (causalModel treatment outcome : Bool) : ℕ :=
  (Finset.univ.filter fun w => interventionalOutcome causalModel treatment w = outcome).card

noncomputable def interventionLaw (treatment causalModel : Bool) : PositiveLaw Bool where
  mass y := if causalModel then (if y = treatment then 3 / 4 else 1 / 4) else 1 / 2
  positive y := by cases causalModel <;> cases treatment <;> cases y <;> norm_num
  sum_eq_one := by cases causalModel <;> cases treatment <;> norm_num [Fintype.sum_bool]

theorem intervention_law_from_uniform_worlds (causalModel treatment outcome : Bool) :
    (interventionLaw treatment causalModel).mass outcome =
      (interventionCount causalModel treatment outcome : ℝ) / 8 := by
  have counts : interventionCount causalModel treatment outcome =
      if causalModel then (if outcome = treatment then 6 else 2) else 4 := by
    cases causalModel <;> cases treatment <;> cases outcome <;> decide
  rw [counts]
  cases causalModel <;> cases treatment <;> cases outcome <;> norm_num [interventionLaw]

theorem same_observations_can_require_distinct_intervention_predictions (treatment : Bool)
    (prediction : PositiveLaw Bool) :
    0 < trainingKL (fun _ : Bool => 1 / 2) (interventionLaw treatment) (fun _ => prediction) := by
  refine shared_prediction_has_positive_risk (fun _ => 1 / 2) _ prediction
    (fun _ => by norm_num) (a := true) (b := false) (by norm_num) (by norm_num) ?_
  intro same
  have atTreatment := congrArg (fun law : PositiveLaw Bool => law.mass treatment) same
  norm_num [interventionLaw] at atTreatment

end ObservationalExample

end OpenCausalScienceAnalysis.Papers.HamEtAl2026CFMWorkshops.CFMTrainingSurface
