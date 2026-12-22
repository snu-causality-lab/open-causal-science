import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.StochasticConditionalIndependence
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.DeletionConditionalSquare
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.DeletionMomentsFromLaw

namespace NPAdjustment

open MeasureTheory Filter ProbabilityTheory
open scoped BigOperators

section
variable {Ω A C D : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  [mC : MeasurableSpace C] [mD : MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
  [mA : MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- If the removed covariates are outcome-irrelevant conditional on treatment
and retained covariates, the variance difference is an integrable weighted
square. Well-definedness only needs the two weighted residual terms. -/
theorem deletion_variance_of_condIndep
    (treatment : Ω → A) (c : Ω → C) (d : Ω → D) (y : Ω → ℝ)
    (ht : Measurable treatment) (hc : Measurable c) (hd : Measurable d) (hym : Measurable y)
    (hCI : CondIndepFun ((mA.prod mC).comap (fun x => (treatment x, c x)))
      (ht.prodMk hc).comap_le d y μ)
    (coeff : A → ℝ) (reg v : A → Ω → ℝ)
    (hy : MemLp y 2 μ)
    (hReg : ∀ a, MemLp (reg a) 2 μ)
    (hRegm : ∀ a, Measurable[mC.comap c] (reg a))
    (hVm : ∀ a, Measurable[mC.comap c] (v a))
    (hVn : ∀ a, 0 ≤ᵐ[μ] v a)
    (hLowMean : μ[y | (mA.prod mC).comap (fun x => (treatment x, c x))]
      =ᵐ[μ] fun x => reg (treatment x) x)
    (hLowSecond : μ[y ^ 2 | (mA.prod mC).comap (fun x => (treatment x, c x))]
      =ᵐ[μ] fun x => v (treatment x) x + reg (treatment x) x ^ 2)
    (hef : ∀ a : A, ∀ᵐ x ∂μ,
      0 < μ[eventOne (treatment ⁻¹' {a}) | (mC.prod mD).comap (fun u => (c u,d u))] x)
    (hec : ∀ a : A, ∀ᵐ x ∂μ, 0 < μ[eventOne (treatment ⁻¹' {a}) | mC.comap c] x)
    (hFine : ∀ a, Integrable (fun x => v a x /
      μ[eventOne (treatment ⁻¹' {a}) | (mC.prod mD).comap (fun u => (c u,d u))] x) μ)
    (hCoarse : ∀ a, Integrable (fun x => v a x /
      μ[eventOne (treatment ⁻¹' {a}) | mC.comap c] x) μ) :
    let ec := fun a => μ[eventOne (treatment ⁻¹' {a}) | mC.comap c]
    let ef := fun a => μ[eventOne (treatment ⁻¹' {a}) | (mC.prod mD).comap (fun x => (c x,d x))]
    let s := fun a x => v a x * (ef a x - ec a x)^2 / (ef a x * ec a x^2)
    variance (adjustmentContrastInfluence μ coeff treatment ef reg y) μ -
        variance (adjustmentContrastInfluence μ coeff treatment ec reg y) μ =
      ∑ a, (coeff a)^2 * (∫ x, s a x ∂μ) ∧
      0 ≤ ∑ a, (coeff a)^2 * (∫ x, s a x ∂μ) := by
  intro ec ef s
  let coarse := mC.comap c
  let fine := (mC.prod mD).comap (fun x => (c x,d x))
  let _ambient : MeasurableSpace Ω := mΩ
  have hcf : coarse ≤ fine :=
    MeasurableSpace.comap_le_comap_of_eq_comp Prod.fst measurable_fst rfl
  have hcm : coarse ≤ mΩ := hc.comap_le
  have hfm : fine ≤ mΩ := (hc.prodMk hd).comap_le
  have hLaw := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hym hd (ht.prodMk hc)).mp hCI
  have hSum : ∀ᵐ x ∂μ, ∑ a, ec a x = 1 :=
    finite_propensity_sum_one hcm ht
  have hVint : ∀ a, Integrable (v a) μ := by
    intro a
    apply (hCoarse a).mono' ((hVm a).mono hcm le_rfl).aestronglyMeasurable
    filter_upwards [hVn a, ae_all_iff.2 hec, hSum] with x hx hp hs
    have he : ec a x ≤ 1 := by
      rw [← hs]
      exact Finset.single_le_sum (fun b _ => (hp b).le) (Finset.mem_univ a)
    rw [Real.norm_eq_abs, abs_of_nonneg hx, le_div_iff₀ (hp a)]
    exact mul_le_of_le_one_right hx he
  have hMean := fun a => deletion_raw_moments_of_same_condDistrib
    treatment c d y ht hc hd hym.aemeasurable id stronglyMeasurable_id
    (hy.integrable (by norm_num)) reg hRegm (fun a => (hReg a).integrable (by norm_num))
    hLowMean hLaw a
  have hSecond := fun a => deletion_raw_moments_of_same_condDistrib
    treatment c d y ht hc hd hym.aemeasurable (fun r => r ^ 2)
    (continuous_id.pow 2).stronglyMeasurable hy.integrable_sq
    (fun a => v a + reg a ^ 2) (fun a => (hVm a).add ((hRegm a).pow_const 2))
    (fun a => (hVint a).add (hReg a).integrable_sq) hLowSecond hLaw a
  exact deletion_influence_variance_from_raw hcf hfm coeff treatment ht ef ec reg v y
    (fun _ => stronglyMeasurable_condExp.measurable)
    (fun _ => stronglyMeasurable_condExp.measurable)
    hef hec hy hReg hRegm hVm hVn hFine hCoarse
    (fun _ => EventuallyEq.rfl) (fun _ => EventuallyEq.rfl)
    (fun a => (hMean a).1) (fun a => (hMean a).2)
    (fun a => (hSecond a).1) (fun a => (hSecond a).2)

end

#print axioms deletion_variance_of_condIndep

end NPAdjustment
