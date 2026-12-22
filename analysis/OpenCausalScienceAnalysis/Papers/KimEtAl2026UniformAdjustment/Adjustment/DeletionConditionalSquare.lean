import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.CenteredActionMoments
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.GeneralInfluenceVariance
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.AdditionInfluenceBridge

namespace NPAdjustment

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal BigOperators

section
variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Conditional centering converts the weighted reciprocal difference into a
nonnegative square. The weight can be unbounded. -/
theorem deletion_conditional_square (hm : m ≤ mΩ)
    (ef ec v : Ω → ℝ) (hefi : Integrable ef μ)
    (hef : ∀ᵐ x ∂μ, 0 < ef x) (hec : ∀ᵐ x ∂μ, 0 < ec x)
    (hEC : Measurable[m] ec) (hV : Measurable[m] v) (hVn : 0 ≤ᵐ[μ] v)
    (hTower : μ[ef | m] =ᵐ[μ] ec)
    (hFine : Integrable (fun x => v x / ef x) μ)
    (hCoarse : Integrable (fun x => v x / ec x) μ) :
    let s := fun x => v x * (ef x - ec x)^2 / (ef x * ec x^2)
    Integrable s μ ∧
      (∫ x, v x / ef x ∂μ) - (∫ x, v x / ec x ∂μ) = (∫ x, s x ∂μ) ∧
      0 ≤ ∫ x, s x ∂μ := by
  intro s
  let w := fun x => v x / ec x^2
  have hw : Measurable[m] w := hV.div (hEC.pow_const 2)
  have hwn : 0 ≤ᵐ[μ] w := by
    filter_upwards [hVn] with x hx
    exact div_nonneg hx (sq_nonneg _)
  have hId : (fun x => v x / ec x) =ᵐ[μ] (fun x => μ[ef | m] x * w x) := by
    filter_upwards [hec, hTower] with x hx ht
    rw [ht]
    dsimp [w]
    field_simp [ne_of_gt hx]
  have hM := integrable_mul_and_integral_condExp hm hefi
    (hef.mono fun _ hx => hx.le) hw hwn (hCoarse.congr hId)
  have hTermI : Integrable (fun x => ef x * w x - v x / ec x) μ :=
    hM.1.sub hCoarse
  have hTerm0 : (∫ x, ef x * w x - v x / ec x ∂μ) = 0 := by
    rw [integral_sub hM.1 hCoarse, hM.2, ← integral_congr_ae hId, sub_self]
  have hS : (fun x => (v x / ef x - v x / ec x) +
      (ef x * w x - v x / ec x)) =ᵐ[μ] s := by
    filter_upwards [hef, hec] with x hf hc
    dsimp [s, w]
    field_simp [ne_of_gt hf, ne_of_gt hc]
    ring
  have hDiff : Integrable (fun x => v x / ef x - v x / ec x) μ := hFine.sub hCoarse
  refine ⟨(hDiff.add hTermI).congr hS, ?_, ?_⟩
  · have hSum : (∫ x, v x / ef x - v x / ec x + (ef x * w x - v x / ec x) ∂μ) =
        (∫ x, v x / ef x - v x / ec x ∂μ) + (∫ x, ef x * w x - v x / ec x ∂μ) :=
      integral_add hDiff hTermI
    rw [← integral_congr_ae hS, hSum, hTerm0, add_zero]
    exact (integral_sub hFine hCoarse).symm
  · apply integral_nonneg_of_ae
    filter_upwards [hef, hVn] with x hx hv
    exact div_nonneg (mul_nonneg hv (sq_nonneg _)) (mul_nonneg hx.le (sq_nonneg _))

end

section
variable {Ω A : Type*} {coarse fine : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype A]
  [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Both actual influence functions use the same outcome regression and
conditional variance. The propensity averages down by the tower rule. -/
theorem deletion_influence_variance_from_raw (hcf : coarse ≤ fine) (hfm : fine ≤ mΩ)
    (coeff : A → ℝ) (treatment : Ω → A) (ht : Measurable treatment)
    (ef ec reg v : A → Ω → ℝ) (y : Ω → ℝ)
    (hEF : ∀ a, Measurable[fine] (ef a)) (hEC : ∀ a, Measurable[coarse] (ec a))
    (hef : ∀ a, ∀ᵐ x ∂μ, 0 < ef a x) (hec : ∀ a, ∀ᵐ x ∂μ, 0 < ec a x)
    (hy : MemLp y 2 μ)
    (hReg : ∀ a, MemLp (reg a) 2 μ) (hRegm : ∀ a, Measurable[coarse] (reg a))
    (hV : ∀ a, Measurable[coarse] (v a)) (hVn : ∀ a, 0 ≤ᵐ[μ] v a)
    (hFine : ∀ a, Integrable (fun x => v a x / ef a x) μ)
    (hCoarse : ∀ a, Integrable (fun x => v a x / ec a x) μ)
    (hPF : ∀ a, μ[eventOne (treatment ⁻¹' {a}) | fine] =ᵐ[μ] ef a)
    (hPC : ∀ a, μ[eventOne (treatment ⁻¹' {a}) | coarse] =ᵐ[μ] ec a)
    (hf₁ : ∀ a, μ[(treatment ⁻¹' {a}).indicator y | fine] =ᵐ[μ] ef a * reg a)
    (hc₁ : ∀ a, μ[(treatment ⁻¹' {a}).indicator y | coarse] =ᵐ[μ] ec a * reg a)
    (hf₂ : ∀ a, μ[(treatment ⁻¹' {a}).indicator (y ^ 2) | fine] =ᵐ[μ]
      ef a * (v a + reg a ^ 2))
    (hc₂ : ∀ a, μ[(treatment ⁻¹' {a}).indicator (y ^ 2) | coarse] =ᵐ[μ]
      ec a * (v a + reg a ^ 2)) :
    let s := fun a x => v a x * (ef a x - ec a x)^2 / (ef a x * ec a x^2)
    variance (adjustmentContrastInfluence μ coeff treatment ef reg y) μ -
        variance (adjustmentContrastInfluence μ coeff treatment ec reg y) μ =
      ∑ a, (coeff a)^2 * (∫ x, s a x ∂μ) ∧
      0 ≤ ∑ a, (coeff a)^2 * (∫ x, s a x ∂μ) := by
  intro s
  have hcm := hcf.trans hfm
  have hact : ∀ a : A, MeasurableSet (treatment ⁻¹' {a}) := fun a =>
    ht (measurableSet_singleton a)
  have hRegf : ∀ a, Measurable[fine] (reg a) := fun a => (hRegm a).mono hcf le_rfl
  have hFCent := fun a => centered_action_moments hfm (hact a)
    hy (hReg a) (hRegf a) (hPF a) (hf₁ a) (hf₂ a)
  have hCCent := fun a => centered_action_moments hcm (hact a)
    hy (hReg a) (hRegm a) (hPC a) (hc₁ a) (hc₂ a)
  have hVF := influence_variance_general hfm coeff treatment ht ef reg v y
    hEF hef hReg hRegf hy hFine (fun a => (hFCent a).1) (fun a => (hFCent a).2)
  have hVC := influence_variance_general hcm coeff treatment ht ec reg v y
    hEC hec hReg hRegm hy hCoarse (fun a => (hCCent a).1) (fun a => (hCCent a).2)
  have hTower : ∀ a, μ[ef a | coarse] =ᵐ[μ] ec a := fun a =>
    ((condExp_congr_ae (hPF a).symm).trans (condExp_condExp_of_le hcf hfm)).trans (hPC a)
  have hEFint : ∀ a, Integrable (ef a) μ := fun a => integrable_condExp.congr (hPF a)
  have hOne := fun a => deletion_conditional_square hcm (ef a) (ec a) (v a)
    (hEFint a) (hef a) (hec a) (hEC a) (hV a) (hVn a) (hTower a) (hFine a) (hCoarse a)
  refine ⟨?_, Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (hOne a).2.2⟩
  dsimp only [adjustmentContrastInfluence]
  rw [hVF,hVC]
  simp only [contrastResidual]
  rw [integral_finsetSum _ (fun a _ => (hFine a).const_mul ((coeff a)^2)),
    integral_finsetSum _ (fun a _ => (hCoarse a).const_mul ((coeff a)^2))]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  simp_rw [integral_const_mul, ← mul_sub]
  exact Finset.sum_congr rfl (fun a _ => congrArg ((coeff a)^2 * ·) (hOne a).2.1)

end

#print axioms deletion_conditional_square
#print axioms deletion_influence_variance_from_raw

end NPAdjustment
