import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.VarianceComparisons
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Measure.WithDensity

namespace NPAdjustment

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal BigOperators

section
variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- Coarse-measurable testing is legitimate even with an unbounded positive weight.
The two density measures agree on the smaller sigma algebra. -/
theorem lintegral_mul_condLExp (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    {f w : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (hw : Measurable[m] w) :
    (∫⁻ x, f x * w x ∂μ) = ∫⁻ x, μ⁻[f | m] x * w x ∂μ := by
  have htrim : (μ.withDensity f).trim hm = (μ.withDensity μ⁻[f | m]).trim hm := by
    refine @Measure.ext Ω m _ _ ?_
    intro s hs
    simp only [trim_measurableSet_eq hm hs, withDensity_apply _ (hm s hs)]
    exact (setLIntegral_condLExp hm μ f hs).symm
  have hwm : Measurable w := hw.mono hm le_rfl
  calc
    _ = ∫⁻ x, w x ∂μ.withDensity f :=
      (lintegral_withDensity_eq_lintegral_mul₀ hf hwm.aemeasurable).symm
    _ = ∫⁻ x, w x ∂(μ.withDensity f).trim hm := (lintegral_trim hm hw).symm
    _ = ∫⁻ x, w x ∂(μ.withDensity μ⁻[f | m]).trim hm := by rw [htrim]
    _ = ∫⁻ x, w x ∂μ.withDensity μ⁻[f | m] := lintegral_trim hm hw
    _ = _ := lintegral_withDensity_eq_lintegral_mul _
      ((measurable_condLExp m μ f).mono hm le_rfl) hwm

/-- A coarse-measurable nonnegative weight can be moved across conditional expectation
with finiteness of the coarse weighted moment alone. No integrability of the
weight by itself and no positivity lower bound are needed. -/
theorem integrable_mul_and_integral_condExp (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    {f w : Ω → ℝ} (hf : Integrable f μ) (hfn : 0 ≤ᵐ[μ] f)
    (hw : Measurable[m] w) (hwn : 0 ≤ᵐ[μ] w)
    (hweighted : Integrable (fun x => μ[f | m] x * w x) μ) :
    Integrable (fun x => f x * w x) μ ∧
      (∫ x, f x * w x ∂μ) = ∫ x, μ[f | m] x * w x ∂μ := by
  have hwm : Measurable w := hw.mono hm le_rfl
  have hm₁ : AEStronglyMeasurable (fun x => f x * w x) μ :=
    hf.1.mul hwm.aestronglyMeasurable
  have hn₁ : 0 ≤ᵐ[μ] (fun x => f x * w x) := by
    filter_upwards [hfn, hwn] with x hfx hwx
    exact mul_nonneg hfx hwx
  have hcn : 0 ≤ᵐ[μ] μ[f | m] := condExp_nonneg hfn
  have hn₂ : 0 ≤ᵐ[μ] (fun x => μ[f | m] x * w x) := by
    filter_upwards [hcn, hwn] with x hx hwx
    exact mul_nonneg hx hwx
  have hli : (∫⁻ x, ENNReal.ofReal (f x * w x) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (μ[f | m] x * w x) ∂μ := calc
    _ = ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (w x) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hfn] with x hx using ENNReal.ofReal_mul hx
    _ = ∫⁻ x, μ⁻[fun x => ENNReal.ofReal (f x) | m] x * ENNReal.ofReal (w x) ∂μ :=
      lintegral_mul_condLExp hm hf.1.aemeasurable.ennreal_ofReal
        hw.ennreal_ofReal
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [condLExp_ofReal m hf hfn, hcn] with x hx hnx
      rw [hx, ENNReal.ofReal_mul hnx]
  refine ⟨⟨hm₁, (hasFiniteIntegral_iff_ofReal hn₁).2 ?_⟩, ?_⟩
  · rw [hli]
    exact (hasFiniteIntegral_iff_ofReal hn₂).1 hweighted.2
  · rw [integral_eq_lintegral_of_nonneg_ae hn₁ hm₁,
      integral_eq_lintegral_of_nonneg_ae hn₂ hweighted.1, hli]

/-- Law of total variance for the fine regression under the coarse sigma algebra.
This uses Bochner conditional expectation rather than finite cells. -/
theorem variance_condExp_split [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    variance f μ = variance (μ[f | m]) μ +
      ∫ x, (f x - μ[f | m] x) ^ 2 ∂μ := by
  let c := μ[f | m]
  let d := f - c
  have hc : MemLp c 2 μ := hf.condExp (m := m) (by norm_num)
  have hd : MemLp d 2 μ := hf.sub hc
  have hdm : μ[d | m] =ᵐ[μ] (0 : Ω → ℝ) := by
    have hcc : μ[c | m] = c :=
      condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp
        (hc.integrable (by norm_num))
    have hcd := condExp_sub (hf.integrable (by norm_num)) (hc.integrable (by norm_num)) m
    rw [hcc] at hcd
    exact hcd.trans (EventuallyEq.of_eq (sub_self c))
  have hdi : (∫ x, d x ∂μ) = 0 := by
    rw [← integral_condExp (m := m) (f := d) hm,
      integral_congr_ae hdm]
    simp only [Pi.zero_apply, integral_zero]
  have hci : (∫ x, c x * d x ∂μ) = 0 := by
    have hmul : μ[c * d | m] =ᵐ[μ] c * μ[d | m] :=
      condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
        (hc.integrable_mul hd) (hd.integrable (by norm_num))
    have heq : μ[c * d | m] =ᵐ[μ] (0 : Ω → ℝ) := by
      filter_upwards [hmul, hdm] with x h₁ h₂
      simpa only [Pi.mul_apply, Pi.zero_apply, h₂, mul_zero] using h₁
    change (∫ x, (c * d) x ∂μ) = 0
    rw [← integral_condExp (m := m) (f := c*d) hm,
      integral_congr_ae heq]
    simp only [Pi.zero_apply, integral_zero]
  have hcov : covariance c d μ = 0 := by
    rw [covariance_eq_sub hc hd]
    change (∫ x, c x * d x ∂μ) - (∫ x, c x ∂μ) * (∫ x, d x ∂μ) = 0
    rw [hci, hdi, mul_zero, sub_zero]
  have hadd : c + d = f := by
    ext x
    change c x + (f x - c x) = f x
    ring
  calc
    _ = variance (c + d) μ := by rw [hadd]
    _ = variance c μ + ∫ x, d x ^ 2 ∂μ := by
      rw [variance_add hc hd, hcov, variance_eq_sub hd, hdi]
      simp only [Pi.pow_apply]
      ring

/-- Exact residual splitting for one action, including integrability of the
squared regression increment divided by propensity. Coarse and fine weighted
variances are integrable in the paper's finite-variance model. -/
theorem residual_addition_action (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    {e mf mc vf vc : Ω → ℝ} (he : Measurable[m] e)
    (hepos : ∀ᵐ x ∂μ, 0 < e x) (hele : ∀ᵐ x ∂μ, e x ≤ 1)
    (hMf : MemLp mf 2 μ) (hMc : MemLp mc 2 μ)
    (hVfm : AEStronglyMeasurable vf μ) (hVfn : 0 ≤ᵐ[μ] vf)
    (hVfi : Integrable (fun x => vf x / e x) μ)
    (hVci : Integrable (fun x => vc x / e x) μ)
    (hvar : vc =ᵐ[μ] μ[fun x => vf x + (mf x - mc x) ^ 2 | m]) :
    Integrable (fun x => (mf x - mc x) ^ 2 / e x) μ ∧
    (∫ x, vc x / e x ∂μ) = (∫ x, vf x / e x ∂μ) +
      ∫ x, (mf x - mc x) ^ 2 / e x ∂μ := by
  have hvf : Integrable vf μ := by
    apply hVfi.mono' hVfm
    filter_upwards [hepos, hele, hVfn] with x hpos hle hnn
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, le_div_iff₀ hpos]
    exact mul_le_of_le_one_right hnn hle
  let f := fun x => vf x + (mf x - mc x) ^ 2
  have hfi : Integrable f μ := hvf.add (hMf.sub hMc).integrable_sq
  have hfn : 0 ≤ᵐ[μ] f := by
    filter_upwards [hVfn] with x hx
    exact add_nonneg hx (sq_nonneg _)
  have hwi : Integrable (fun x => μ[f | m] x * (e x)⁻¹) μ := by
    apply hVci.congr
    filter_upwards [hvar] with x hx
    rw [hx, div_eq_mul_inv]
  have hwi_eq : (fun x => vc x / e x) =ᵐ[μ] (fun x => μ[f | m] x * (e x)⁻¹) := by
    filter_upwards [hvar] with x hx
    rw [hx, div_eq_mul_inv]
  obtain ⟨hfw, hfw_eq⟩ := integrable_mul_and_integral_condExp hm hfi hfn he.inv
    (hepos.mono fun x hx => inv_nonneg.mpr hx.le) hwi
  have hfactor : ∀ x, f x * (e x)⁻¹ =
      vf x / e x + (mf x - mc x) ^ 2 / e x := by
    intro x
    simp only [f, add_mul, div_eq_mul_inv]
  have hd : Integrable (fun x => (mf x - mc x) ^ 2 / e x) μ := by
    apply (hfw.sub hVfi).congr
    filter_upwards with x
    change f x * (e x)⁻¹ - vf x / e x = _
    rw [hfactor, add_sub_cancel_left]
  refine ⟨hd, ?_⟩
  calc
    _ = ∫ x, μ[f | m] x * (e x)⁻¹ ∂μ := integral_congr_ae hwi_eq
    _ = ∫ x, f x * (e x)⁻¹ ∂μ := hfw_eq.symm
    _ = ∫ x, vf x / e x + (mf x - mc x) ^ 2 / e x ∂μ :=
      integral_congr_ae (Eventually.of_forall hfactor)
    _ = _ := integral_add hVfi hd

end

section
variable {Ω A : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [Fintype A]

/-- Summed outcome regression for a fixed contrast. -/
def contrastRegression (coeff : A → ℝ) (reg : A → Ω → ℝ) : Ω → ℝ :=
  fun x => ∑ a, coeff a * reg a x

/-- Diagonal residual contribution to the contrast influence-function variance. -/
noncomputable def contrastResidual (coeff : A → ℝ) (e v : A → Ω → ℝ) : Ω → ℝ :=
  fun x => ∑ a, coeff a ^ 2 * (v a x / e a x)

/-- Addition comparison for arbitrary probability spaces, finite action space,
and positive propensity without a uniform lower bound. The observational CI
enters through the stated common propensity and two conditional-moment equations.
The first conclusion is the exact gap and the second its nonnegative sign. -/
theorem add_measure_identity_and_nonneg [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (coeff : A → ℝ) (e mf mc vf vc : A → Ω → ℝ)
    (he : ∀ a, Measurable[m] (e a)) (hepos : ∀ a, ∀ᵐ x ∂μ, 0 < e a x)
    (hesum : ∀ᵐ x ∂μ, ∑ a, e a x = 1)
    (hMf : ∀ a, MemLp (mf a) 2 μ) (hMc : ∀ a, MemLp (mc a) 2 μ)
    (hVfm : ∀ a, AEStronglyMeasurable (vf a) μ) (hVfn : ∀ a, 0 ≤ᵐ[μ] vf a)
    (hVfi : ∀ a, Integrable (fun x => vf a x / e a x) μ)
    (hVci : ∀ a, Integrable (fun x => vc a x / e a x) μ)
    (hmean : ∀ a, mc a =ᵐ[μ] μ[mf a | m])
    (hvar : ∀ a, vc a =ᵐ[μ] μ[fun x => vf a x + (mf a x - mc a x) ^ 2 | m]) :
    let delta := fun a x => mf a x - mc a x
    let squareGap := fun x => contrastResidual coeff e (fun a x => (delta a x)^2) x -
        (contrastRegression coeff delta x)^2
    let coarseVariance := (∫ x, contrastResidual coeff e vc x ∂μ) +
      variance (contrastRegression coeff mc) μ
    let fineVariance := (∫ x, contrastResidual coeff e vf x ∂μ) +
      variance (contrastRegression coeff mf) μ
    coarseVariance - fineVariance = (∫ x, squareGap x ∂μ) ∧
      0 ≤ ∫ x, squareGap x ∂μ := by
  let delta := fun a x => mf a x - mc a x
  let dsq := fun a x => (delta a x)^2
  let Rc := contrastResidual coeff e vc
  let Rf := contrastResidual coeff e vf
  let Rd := contrastResidual coeff e dsq
  let Mc := contrastRegression coeff mc
  let Mf := contrastRegression coeff mf
  let Md := contrastRegression coeff delta
  have hele : ∀ a, ∀ᵐ x ∂μ, e a x ≤ 1 := by
    intro a
    filter_upwards [ae_all_iff.2 hepos, hesum] with x hxp hxs
    rw [← hxs]
    exact Finset.single_le_sum (fun b _ => (hxp b).le) (Finset.mem_univ a)
  have hAct := fun a => residual_addition_action hm (he a) (hepos a) (hele a)
    (hMf a) (hMc a) (hVfm a) (hVfn a) (hVfi a) (hVci a) (hvar a)
  have hRd : Integrable Rd μ := integrable_finsetSum Finset.univ
    (fun a _ => (hAct a).1.const_mul (coeff a ^ 2))
  have hR : (∫ x, Rc x ∂μ) = (∫ x, Rf x ∂μ) + ∫ x, Rd x ∂μ := by
    have h_each : ∀ a, (∫ x, coeff a ^ 2 * (vc a x / e a x) ∂μ) =
        (∫ x, coeff a ^ 2 * (vf a x / e a x) ∂μ) +
          ∫ x, coeff a ^ 2 * (dsq a x / e a x) ∂μ := by
      intro a
      simp_rw [integral_const_mul]
      rw [(hAct a).2]
      simp only [dsq, delta, mul_add]
    change (∫ x, ∑ a, coeff a ^ 2 * (vc a x / e a x) ∂μ) =
      (∫ x, ∑ a, coeff a ^ 2 * (vf a x / e a x) ∂μ) +
        ∫ x, ∑ a, coeff a ^ 2 * (dsq a x / e a x) ∂μ
    rw [integral_finsetSum _ (fun a _ => (hVci a).const_mul _),
      integral_finsetSum _ (fun a _ => (hVfi a).const_mul _),
      integral_finsetSum _ (fun a _ => (hAct a).1.const_mul _),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => h_each a)
  have hMflp : MemLp Mf 2 μ := memLp_finsetSum Finset.univ
    (fun a _ => (hMf a).const_mul (coeff a))
  have hMclp : MemLp Mc 2 μ := memLp_finsetSum Finset.univ
    (fun a _ => (hMc a).const_mul (coeff a))
  have hMdEq : Md = Mf - Mc := by
    funext x
    simp only [Md, Mf, Mc, contrastRegression, delta, mul_sub,
      Finset.sum_sub_distrib, Pi.sub_apply]
  have hMdSqi : Integrable (fun x => (Md x) ^ 2) μ := by
    rw [hMdEq]
    exact (hMflp.sub hMclp).integrable_sq
  have hMmean : μ[Mf | m] =ᵐ[μ] Mc := by
    let term := fun a x => coeff a * mf a x
    have hsum := condExp_finsetSum (s := Finset.univ) (f := term)
      (fun a _ => (hMf a).const_mul (coeff a) |>.integrable (by norm_num)) m
    have hMfSum : (∑ a, term a) = Mf := by
      funext x
      simp [Mf, term, contrastRegression, Finset.sum_apply]
    rw [hMfSum] at hsum
    have hterm : ∀ a, μ[term a | m] =ᵐ[μ] (fun x => coeff a * mc a x) := by
      intro a
      have hmul := condExp_smul (coeff a) (mf a) m (μ := μ)
      change μ[term a | m] =ᵐ[μ] (fun x => coeff a * μ[mf a | m] x) at hmul
      refine hmul.trans ?_
      filter_upwards [hmean a] with x hx
      rw [hx]
    refine hsum.trans ?_
    filter_upwards [ae_all_iff.2 hterm] with x hx
    simp only [Finset.sum_apply, Mc, contrastRegression]
    exact Finset.sum_congr rfl (fun a _ => hx a)
  have hM : variance Mf μ = variance Mc μ + ∫ x, (Md x)^2 ∂μ := by
    rw [variance_condExp_split hm hMflp, variance_congr hMmean]
    congr 1
    apply integral_congr_ae
    filter_upwards [hMmean] with x hx
    rw [hMdEq]
    change (Mf x - μ[Mf | m] x)^2 = (Mf x - Mc x)^2
    rw [hx]
  change ((∫ x, Rc x ∂μ) + variance Mc μ) -
      ((∫ x, Rf x ∂μ) + variance Mf μ) =
        (∫ x, Rd x - (Md x)^2 ∂μ) ∧ 0 ≤ (∫ x, Rd x - (Md x)^2 ∂μ)
  refine ⟨?_, ?_⟩
  · rw [integral_sub hRd hMdSqi, hR, hM]
    ring
  · apply integral_nonneg_of_ae
    filter_upwards [ae_all_iff.2 hepos, hesum] with x hxp hxs
    have hgap := action_gap_nonneg (fun a => e a x)
      (fun a => coeff a * delta a x) hxp hxs
    simpa only [Rd, Md, contrastResidual, contrastRegression, dsq,
      mul_pow, div_eq_mul_inv, mul_assoc, Pi.zero_apply] using hgap

end

#print axioms lintegral_mul_condLExp
#print axioms integrable_mul_and_integral_condExp
#print axioms variance_condExp_split
#print axioms residual_addition_action
#print axioms add_measure_identity_and_nonneg

end NPAdjustment
