import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.StochasticConditionalIndependence
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.EventFactorization
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.AdditionInfluenceBridge

namespace NPAdjustment

open MeasureTheory Filter ProbabilityTheory

section
variable {Ω A C D : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  [mC : MeasurableSpace C] [mD : MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
  [mA : MeasurableSpace A] [Fintype A] [StandardBorelSpace A] [Nonempty A]
  [MeasurableSingletonClass A] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Under stochastic conditional independence, adding the extra covariates
has the stated exact effect on the actual contrast influence variance. -/
theorem addition_variance_of_condIndep
    (treatment : Ω → A) (c : Ω → C) (d : Ω → D)
    (ht : Measurable treatment) (hc : Measurable c) (hd : Measurable d)
    (hCI : CondIndepFun (mC.comap c) hc.comap_le d treatment μ)
    (coeff : A → ℝ) (mf mc vf vc : A → Ω → ℝ) (y : Ω → ℝ)
    (hepos : ∀ a : A, ∀ᵐ x ∂μ, 0 < μ[eventOne (treatment ⁻¹' {a}) | mC.comap c] x)
    (hy : MemLp y 2 μ)
    (hMf : ∀ a, MemLp (mf a) 2 μ) (hMc : ∀ a, MemLp (mc a) 2 μ)
    (hMfm : ∀ a, Measurable[(mC.prod mD).comap (fun x => (c x,d x))] (mf a))
    (hMcm : ∀ a, Measurable[mC.comap c] (mc a))
    (hVfm : ∀ a, AEStronglyMeasurable (vf a) μ)
    (hVfi : ∀ a, Integrable (fun x => vf a x /
      μ[eventOne (treatment ⁻¹' {a}) | mC.comap c] x) μ)
    (hVci : ∀ a, Integrable (fun x => vc a x /
      μ[eventOne (treatment ⁻¹' {a}) | mC.comap c] x) μ)
    (hf₁ : ∀ a, μ[(treatment ⁻¹' {a}).indicator y | (mC.prod mD).comap (fun x => (c x,d x))]
      =ᵐ[μ] μ[eventOne (treatment ⁻¹' {a}) | (mC.prod mD).comap (fun x => (c x,d x))] * mf a)
    (hc₁ : ∀ a, μ[(treatment ⁻¹' {a}).indicator y | mC.comap c] =ᵐ[μ]
      μ[eventOne (treatment ⁻¹' {a}) | mC.comap c] * mc a)
    (hf₂ : ∀ a, μ[(treatment ⁻¹' {a}).indicator (y ^ 2) |
      (mC.prod mD).comap (fun x => (c x,d x))] =ᵐ[μ]
      μ[eventOne (treatment ⁻¹' {a}) | (mC.prod mD).comap (fun x => (c x,d x))] *
        (vf a + mf a ^ 2))
    (hc₂ : ∀ a, μ[(treatment ⁻¹' {a}).indicator (y ^ 2) | mC.comap c] =ᵐ[μ]
      μ[eventOne (treatment ⁻¹' {a}) | mC.comap c] * (vc a + mc a ^ 2)) :
    let ec := fun a => μ[eventOne (treatment ⁻¹' {a}) | mC.comap c]
    let ef := fun a => μ[eventOne (treatment ⁻¹' {a}) | (mC.prod mD).comap (fun x => (c x,d x))]
    let delta := fun a x => mf a x - mc a x
    let squareGap := fun x => contrastResidual coeff ec (fun a x => (delta a x)^2) x -
        (contrastRegression coeff delta x)^2
    variance (adjustmentContrastInfluence μ coeff treatment ec mc y) μ -
      variance (adjustmentContrastInfluence μ coeff treatment ef mf y) μ =
        (∫ x, squareGap x ∂μ) ∧ 0 ≤ ∫ x, squareGap x ∂μ := by
  intro ec ef delta squareGap
  let coarse := mC.comap c
  let fine := (mC.prod mD).comap (fun x => (c x,d x))
  let _ambient : MeasurableSpace Ω := mΩ
  have hcf : coarse ≤ fine :=
    MeasurableSpace.comap_le_comap_of_eq_comp Prod.fst measurable_fst rfl
  have hfm : fine ≤ mΩ := (hc.prodMk hd).comap_le
  have hEq : ∀ a, ef a =ᵐ[μ] ec a := common_propensity_of_condIndep ht hc hd hCI
  have hFact := fun a s hs => event_factorization_of_same_propensity hcf hfm
    (ht (measurableSet_singleton a)) (hEq a) s hs
  have hFine₁ := fun a => (hf₁ a).trans ((hEq a).mul (EventuallyEq.rfl (f := mf a)))
  have hFine₂ := fun a => (hf₂ a).trans ((hEq a).mul (EventuallyEq.rfl (f := vf a + mf a ^ 2)))
  have hI := add_influence_variance_from_raw hcf hfm coeff treatment ht ec mf mc vf vc y
    (fun _ => stronglyMeasurable_condExp.measurable) hepos hy hMf hMc hMfm hMcm
    hVfm hVfi hVci (fun _ => EventuallyEq.rfl) hFact hFine₁ hc₁ hFine₂ hc₂
  have hSame : adjustmentContrastInfluence μ coeff treatment ef mf y =ᵐ[μ]
      adjustmentContrastInfluence μ coeff treatment ec mf y := by
    filter_upwards [ae_all_iff.2 hEq] with x hx
    simp only [adjustmentContrastInfluence, contrastRegression, actionResidual, Pi.add_apply]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [hx a]
  rw [variance_congr hSame]
  exact hI

end

#print axioms addition_variance_of_condIndep

end NPAdjustment
