import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.StochasticConditionalIndependence
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.AdditionInfluenceBridge
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.DeletionMomentsFromLaw

namespace NPAdjustment

open MeasureTheory Filter ProbabilityTheory

section
variable {Ω A C D : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  [mC : MeasurableSpace C] [mD : MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
  [mA : MeasurableSpace A] [Fintype A] [StandardBorelSpace A] [Nonempty A]
  [MeasurableSingletonClass A] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Treatment and outcome conditional independence together preserve the
actual adjustment influence function for every finite-treatment contrast. -/
theorem adjustment_influence_eq_of_two_condIndep
    (treatment : Ω → A) (c : Ω → C) (d : Ω → D) (y : Ω → ℝ)
    (ht : Measurable treatment) (hc : Measurable c) (hd : Measurable d) (hym : Measurable y)
    (hTreatment : CondIndepFun (mC.comap c) hc.comap_le d treatment μ)
    (hOutcome : CondIndepFun ((mA.prod mC).comap (fun x => (treatment x, c x)))
      (ht.prodMk hc).comap_le d y μ)
    (coeff : A → ℝ) (mf mc : A → Ω → ℝ) (hy : Integrable y μ)
    (hMc : ∀ a, Integrable (mc a) μ) (hMcm : ∀ a, Measurable[mC.comap c] (mc a))
    (hLowMean : μ[y | (mA.prod mC).comap (fun x => (treatment x, c x))]
      =ᵐ[μ] fun x => mc (treatment x) x)
    (hFineRaw : ∀ a, μ[(treatment ⁻¹' {a}).indicator y | (mC.prod mD).comap (fun x => (c x,d x))]
      =ᵐ[μ] μ[eventOne (treatment ⁻¹' {a}) | (mC.prod mD).comap (fun x => (c x,d x))] * mf a)
    (hepos : ∀ a : A, ∀ᵐ x ∂μ, 0 < μ[eventOne (treatment ⁻¹' {a}) | mC.comap c] x) :
    let ec := fun a => μ[eventOne (treatment ⁻¹' {a}) | mC.comap c]
    let ef := fun a => μ[eventOne (treatment ⁻¹' {a}) | (mC.prod mD).comap (fun x => (c x,d x))]
    adjustmentContrastInfluence μ coeff treatment ef mf y =ᵐ[μ]
      adjustmentContrastInfluence μ coeff treatment ec mc y := by
  intro ec ef
  have hEq : ∀ a, ef a =ᵐ[μ] ec a := common_propensity_of_condIndep ht hc hd hTreatment
  have hLaw := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hym hd (ht.prodMk hc)).mp hOutcome
  have hMom := fun a => deletion_raw_moments_of_same_condDistrib
    treatment c d y ht hc hd hym.aemeasurable id stronglyMeasurable_id
    hy mc hMcm hMc hLowMean hLaw a
  have hRegEq : ∀ a, mf a =ᵐ[μ] mc a := by
    intro a
    have hRaw := (hFineRaw a).symm.trans (hMom a).1
    filter_upwards [hRaw, hEq a, hepos a] with x hr hp hp0
    change ef a x * mf a x = ef a x * mc a x at hr
    rw [hp] at hr
    exact mul_left_cancel₀ (ne_of_gt hp0) hr
  have hG : contrastRegression coeff mf =ᵐ[μ] contrastRegression coeff mc := by
    filter_upwards [ae_all_iff.2 hRegEq] with x hm
    exact Finset.sum_congr rfl (fun a _ => by rw [hm a])
  have hSameMean := integral_congr_ae hG
  filter_upwards [ae_all_iff.2 hEq, ae_all_iff.2 hRegEq, hG] with x hx hm hg
  simp only [adjustmentContrastInfluence, Pi.add_apply, hg, hSameMean]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  change coeff a * ((treatment ⁻¹' {a}).indicator (y - mf a) x / ef a x) =
    coeff a * ((treatment ⁻¹' {a}).indicator (y - mc a) x / ec a x)
  rw [hx a]
  by_cases ha : x ∈ treatment ⁻¹' {a}
  · simp only [Set.indicator_of_mem ha, Pi.sub_apply, hm a]
  · simp only [Set.indicator_of_notMem ha]

end

#print axioms adjustment_influence_eq_of_two_condIndep

end NPAdjustment
