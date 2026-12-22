import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.AdditionMomentTower
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.ConditionalPropensity
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.CenteredActionMoments
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.GeneralInfluenceVariance

namespace NPAdjustment

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal BigOperators

section
variable {Ω A : Type*} {coarse fine : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype A]
  [MeasurableSpace A] [MeasurableSingletonClass A]

/-- The actual contrast influence function, centered by the mean of the
contrast regression. -/
noncomputable def adjustmentContrastInfluence (μ : Measure Ω) (coeff : A → ℝ)
    (treatment : Ω → A) (e reg : A → Ω → ℝ) (y : Ω → ℝ) : Ω → ℝ :=
  let g := contrastRegression coeff reg
  contrastRegression coeff
    (fun a => actionResidual (treatment ⁻¹' {a}) (e a) y (reg a)) +
      (fun x => g x - (∫ u, g u ∂μ))

/-- Exact comparison between coarse and fine adjustment influence functions in
the addition case. The action/fine-event factorization gives the common
propensity. Raw action moments instantiate the conditional regressions and
variances. No lower bound on the positive propensity is required. -/
theorem add_influence_variance_from_raw (hcf : coarse ≤ fine) (hfm : fine ≤ mΩ)
    (coeff : A → ℝ) (treatment : Ω → A) (ht : Measurable treatment)
    (e mf mc vf vc : A → Ω → ℝ) (y : Ω → ℝ)
    (he : ∀ a, Measurable[coarse] (e a)) (hepos : ∀ a, ∀ᵐ x ∂μ, 0 < e a x)
    (hy : MemLp y 2 μ)
    (hMf : ∀ a, MemLp (mf a) 2 μ) (hMc : ∀ a, MemLp (mc a) 2 μ)
    (hMfm : ∀ a, Measurable[fine] (mf a)) (hMcm : ∀ a, Measurable[coarse] (mc a))
    (hVfm : ∀ a, AEStronglyMeasurable (vf a) μ)
    (hVfi : ∀ a, Integrable (fun x => vf a x / e a x) μ)
    (hVci : ∀ a, Integrable (fun x => vc a x / e a x) μ)
    (hProp : ∀ a, μ[eventOne (treatment ⁻¹' {a}) | coarse] =ᵐ[μ] e a)
    (hFact : ∀ a s, MeasurableSet[fine] s →
      μ[eventOne ((treatment ⁻¹' {a}) ∩ s) | coarse] =ᵐ[μ]
        μ[eventOne (treatment ⁻¹' {a}) | coarse] * μ[eventOne s | coarse])
    (hf₁ : ∀ a, μ[(treatment ⁻¹' {a}).indicator y | fine] =ᵐ[μ] e a * mf a)
    (hc₁ : ∀ a, μ[(treatment ⁻¹' {a}).indicator y | coarse] =ᵐ[μ] e a * mc a)
    (hf₂ : ∀ a, μ[(treatment ⁻¹' {a}).indicator (y ^ 2) | fine] =ᵐ[μ]
      e a * (vf a + mf a ^ 2))
    (hc₂ : ∀ a, μ[(treatment ⁻¹' {a}).indicator (y ^ 2) | coarse] =ᵐ[μ]
      e a * (vc a + mc a ^ 2)) :
    let delta := fun a x => mf a x - mc a x
    let squareGap := fun x => contrastResidual coeff e (fun a x => (delta a x)^2) x -
        (contrastRegression coeff delta x)^2
    variance (adjustmentContrastInfluence μ coeff treatment e mc y) μ -
        variance (adjustmentContrastInfluence μ coeff treatment e mf y) μ =
      (∫ x, squareGap x ∂μ) ∧ 0 ≤ ∫ x, squareGap x ∂μ := by
  have hcm := hcf.trans hfm
  have hact : ∀ a : A, MeasurableSet (treatment ⁻¹' {a}) := fun a =>
    ht (measurableSet_singleton a)
  have hPropF : ∀ a, μ[eventOne (treatment ⁻¹' {a}) | fine] =ᵐ[μ] e a := fun a =>
    (condExp_event_same_of_factorization hcf hfm (hact a) (hFact a)).trans (hProp a)
  have eSum : ∀ᵐ x ∂μ, ∑ a, e a x = 1 := by
    have hs := finite_propensity_sum_one hcm ht (μ := μ)
    filter_upwards [ae_all_iff.2 hProp, hs] with x hx hsx
    exact (Finset.sum_congr rfl (fun a _ => (hx a).symm)).trans hsx
  have hFCent := fun a => centered_action_moments hfm (hact a)
    hy (hMf a) (hMfm a) (hPropF a) (hf₁ a) (hf₂ a)
  have hCCent := fun a => centered_action_moments hcm (hact a)
    hy (hMc a) (hMcm a) (hProp a) (hc₁ a) (hc₂ a)
  have hVfn : ∀ a, 0 ≤ᵐ[μ] vf a := by
    intro a
    have hnonN : 0 ≤ᵐ[μ] (treatment ⁻¹' {a}).indicator
        (fun x => (y x - mf a x)^2) := by
      filter_upwards with x
      by_cases hx : x ∈ treatment ⁻¹' {a}
      · simpa only [Pi.zero_apply, Set.indicator_of_mem hx] using sq_nonneg (y x - mf a x)
      · simp only [Pi.zero_apply, Set.indicator_of_notMem hx, le_refl]
    have hnon := condExp_nonneg (m := fine) hnonN
    filter_upwards [hnon, (hFCent a).2, hepos a] with x hneg hvar hx
    change 0 ≤ μ[(treatment ⁻¹' {a}).indicator (fun u => (y u - mf a u)^2) | fine] x at hneg
    rw [hvar] at hneg
    change 0 ≤ e a x * vf a x at hneg
    exact nonneg_of_mul_nonneg_right hneg hx
  have hVfu : ∀ a, Integrable (vf a) μ := by
    intro a
    apply (hVfi a).mono' (hVfm a)
    filter_upwards [hepos a, hVfn a, ae_all_iff.2 hepos, eSum] with x hp hv hps hs
    have hle : e a x ≤ 1 := by
      rw [← hs]
      exact Finset.single_le_sum (fun b _ => (hps b).le) (Finset.mem_univ a)
    rw [Real.norm_eq_abs, abs_of_nonneg hv, le_div_iff₀ hp]
    exact mul_le_of_le_one_right hv hle
  have hMoment := fun a => addition_moments_from_raw_moments hcf hfm (he a) (hepos a)
    (hMf a) (hMc a) (hMcm a) (hVfu a) (hf₁ a) (hc₁ a) (hf₂ a) (hc₂ a)
  have hID := add_measure_identity_and_nonneg hcm coeff e mf mc vf vc he hepos eSum
    hMf hMc hVfm hVfn hVfi hVci (fun a => (hMoment a).1) (fun a => (hMoment a).2)
  have hVF := influence_variance_general hfm coeff treatment ht e mf vf y
    (fun a => (he a).mono hcf le_rfl) hepos hMf hMfm hy hVfi
    (fun a => (hFCent a).1) (fun a => (hFCent a).2)
  have hVC := influence_variance_general hcm coeff treatment ht e mc vc y
    he hepos hMc hMcm hy hVci (fun a => (hCCent a).1) (fun a => (hCCent a).2)
  dsimp only [adjustmentContrastInfluence]
  rw [hVC, hVF]
  exact hID

end

#print axioms add_influence_variance_from_raw

end NPAdjustment
