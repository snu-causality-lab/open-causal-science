module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# A Structural View of Query Misspecification in Causal Foundation Models

Ham et al., *A Structural View of Query Misspecification in Causal Foundation
Models* (ICML SPIGM 2026). <https://openreview.net/forum?id=HZ2mgJ8OJs>
Paper PDF SHA-256 `5c75aafb855f8e4bc025d2bce7c0b7b9e071eb288c75ea00ce230a2ba96b7696`.

The parallel results are in Ham et al., *Causal Foundation Models Perform
Better without Post-treatment Variables* (ICML FMSD 2026).
<https://openreview.net/forum?id=ULoLF1aOo1>

These results concern probability laws at a fixed intervention and
pre-treatment stratum. The Gaussian conditional laws are obtained by
disintegration and hold almost everywhere for the conditioning variable.
The finite Gaussian KL formulas use positive noise variances. The KL
divergence below is Mathlib's measure-theoretic definition.

SPIGM Proposition 5.1 and FMSD Proposition 3.1 are proved in
`OpenCausalScienceAnalysis.Papers.HamEtAl2026CFMWorkshops.CFMPostTreatment.PotentialOutcomes.bias_decomposition` for finite populations
and `OpenCausalScienceAnalysis.Papers.HamEtAl2026CFMWorkshops.CFMPostTreatment.PotentialOutcomes.bias_decomposition_integral` for
integrable outcomes with given arm-specific query means.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace OpenCausalScienceAnalysis.Papers.HamEtAl2026CFMWorkshops.CFMQueryMisspecification

/-- SPIGM Proposition 6.1 and FMSD Proposition C.14, pointwise Gibbs
strictness on the set of differing laws, from SPIGM Lemma A.6 and FMSD
Lemma C.12. The divergence may be infinite. -/
theorem proposition_6_1_kl {Y Z : Type*} [MeasurableSpace Y] (p : Measure Y)
    [IsProbabilityMeasure p] (q : Z → Measure Y) (hq : ∀ z, IsProbabilityMeasure (q z))
    {z : Z} (hdiff : q z ≠ p) : 0 < klDiv p (q z) := by
  let := hq z
  exact pos_iff_ne_zero.mpr (fun hzero => hdiff ((klDiv_eq_zero_iff.mp hzero).symm))

/-- The strict gap holds almost everywhere on the subset where the laws differ. -/
theorem proposition_6_1_kl_ae {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (p : Measure Y) [IsProbabilityMeasure p] (q : Z → Measure Y)
    (hq : ∀ z, IsProbabilityMeasure (q z)) (μ : Measure Z)
    (hDiff : MeasurableSet {z | q z ≠ p}) :
    ∀ᵐ z ∂(μ.restrict {z | q z ≠ p}), 0 < klDiv p (q z) := by
  exact (ae_restrict_iff' hDiff).mpr
    (ae_of_all _ fun _ hd => proposition_6_1_kl p q hq hd)

/-- Expected log density under the true law, with respect to a common reference measure. -/
noncomputable def expectedLogLikelihood {Y : Type*} [MeasurableSpace Y]
    (reference p q : Measure Y) : ℝ :=
  ∫ y, Real.log (q.rnDeriv reference y).toReal ∂p

private lemma llr_eq_log_density_sub_ae {Y : Type*} [MeasurableSpace Y]
    {reference p q : Measure Y} [SigmaFinite reference] [SigmaFinite p] [SigmaFinite q]
    (hp : p ≪ reference) (hq : q ≪ reference) (hpq : p ≪ q) :
    llr p q =ᵐ[p] fun y =>
      Real.log (p.rnDeriv reference y).toReal - Real.log (q.rnDeriv reference y).toReal := by
  filter_upwards [hpq (Measure.rnDeriv_eq_div hp hq), Measure.rnDeriv_pos hp,
    hpq (Measure.rnDeriv_pos hq), hp (p.rnDeriv_lt_top reference),
    hp (q.rnDeriv_lt_top reference)] with y hratio hp_pos hq_pos hp_lt hq_lt
  rw [llr, hratio, ENNReal.toReal_div,
    Real.log_div (ENNReal.toReal_pos hp_pos.ne' hp_lt.ne).ne'
      (ENNReal.toReal_pos hq_pos.ne' hq_lt.ne).ne']

/-- SPIGM Lemma A.7 and FMSD Lemma C.13 as the expected log-likelihood gap.
Integrability under the true law makes each logged density expectation a finite
real number. -/
theorem lemma_A_7_ell_kl {Y : Type*} [MeasurableSpace Y]
    {reference p q : Measure Y} [SigmaFinite reference] [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (hp : p ≪ reference) (hq : q ≪ reference) (hpq : p ≪ q)
    (hpint : Integrable (fun y => Real.log (p.rnDeriv reference y).toReal) p)
    (hqint : Integrable (fun y => Real.log (q.rnDeriv reference y).toReal) p) :
    klDiv p q ≠ ∞ ∧ (klDiv p q).toReal =
      expectedLogLikelihood reference p p - expectedLogLikelihood reference p q := by
  have hllr := llr_eq_log_density_sub_ae hp hq hpq
  exact ⟨klDiv_ne_top hpq ((hpint.sub hqint).congr hllr.symm), by
    rw [toReal_klDiv_of_measure_eq hpq (by simp), integral_congr_ae hllr, integral_sub hpint hqint]
    rfl⟩

/-- The expected log-likelihood comparison in SPIGM Proposition 6.1 and
FMSD Proposition C.14, with all log densities integrable under the true law. -/
theorem strategy_log_likelihood_gap {Y : Type*} [MeasurableSpace Y]
    {reference p qA qB : Measure Y} [SigmaFinite reference] [IsProbabilityMeasure p]
    [IsProbabilityMeasure qA] [IsProbabilityMeasure qB] (hp : p ≪ reference)
    (hqA : qA ≪ reference) (hqB : qB ≪ reference) (hpA : p ≪ qA) (hpB : p ≪ qB)
    (hpint : Integrable (fun y => Real.log (p.rnDeriv reference y).toReal) p)
    (hAint : Integrable (fun y => Real.log (qA.rnDeriv reference y).toReal) p)
    (hBint : Integrable (fun y => Real.log (qB.rnDeriv reference y).toReal) p) :
    (expectedLogLikelihood reference p qA - expectedLogLikelihood reference p qB =
      (klDiv p qB).toReal - (klDiv p qA).toReal) ∧
    (expectedLogLikelihood reference p qB < expectedLogLikelihood reference p qA ↔
      (klDiv p qA).toReal < (klDiv p qB).toReal) := by
  have hgap : expectedLogLikelihood reference p qA - expectedLogLikelihood reference p qB =
      (klDiv p qB).toReal - (klDiv p qA).toReal := by
    rw [(lemma_A_7_ell_kl hp hqA hpA hpint hAint).2, (lemma_A_7_ell_kl hp hqB hpB hpint hBint).2]
    ring
  exact ⟨hgap, by rw [← sub_pos, hgap, sub_pos]⟩

/-- The pointwise limit step in SPIGM Proposition 6.1 and FMSD Proposition
C.14. With the finite log-score gap above, the omitted-query score eventually
exceeds the fixed conditioned-query score as the omitted-query KL tends to
zero. -/
theorem eventually_omitted_query_log_likelihood_gt {ι : Type*} {l : Filter ι}
    (ellA klA : ι → ℝ) (ellB klB : ℝ) (hB : 0 < klB)
    (hgap : ∀ i, ellA i - ellB = klB - klA i)
    (hA : Filter.Tendsto klA l (𝓝 0)) : ∀ᶠ i in l, ellB < ellA i := by
  filter_upwards [(tendsto_order.1 hA).2 klB hB] with i hi
  rw [← sub_pos, hgap i]
  exact sub_pos.mpr hi

/-- SPIGM Proposition 6.1 and FMSD Proposition C.14, strict expected
log-likelihood inequality at exact recovery by strategy A. -/
theorem proposition_6_1_ell {Y : Type*} [MeasurableSpace Y]
    {reference p q : Measure Y} [SigmaFinite reference] [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (hp : p ≪ reference) (hq : q ≪ reference) (hpq : p ≪ q)
    (hpint : Integrable (fun y => Real.log (p.rnDeriv reference y).toReal) p)
    (hqint : Integrable (fun y => Real.log (q.rnDeriv reference y).toReal) p)
    (hdiff : q ≠ p) : expectedLogLikelihood reference p q < expectedLogLikelihood reference p p := by
  have ⟨hfinite, hgap⟩ := lemma_A_7_ell_kl hp hq hpq hpint hqint
  have hne : klDiv p q ≠ 0 := fun h => hdiff ((klDiv_eq_zero_iff.mp h).symm)
  exact sub_pos.mp (hgap ▸ ENNReal.toReal_pos hne hfinite)

private lemma log_gaussianPDFReal (m x : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    Real.log (gaussianPDFReal m v x) =
      -Real.log (2 * Real.pi * (v : ℝ)) / 2 - (x - m) ^ 2 / (2 * (v : ℝ)) := by
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have harg : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  unfold gaussianPDFReal
  rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 harg).ne')
    (Real.exp_pos _).ne', Real.log_inv, Real.log_sqrt harg.le, Real.log_exp]
  ring

private lemma shifted_gaussian_square_integrable (m a : ℝ) (v : ℝ≥0) :
    Integrable (fun x => (x - a) ^ 2) (gaussianReal m v) := by
  exact ((memLp_id_gaussianReal (μ := m) (v := v) 2).sub (memLp_const a)).integrable_sq

private lemma integral_shifted_gaussian_square (m a : ℝ) (v : ℝ≥0) :
    ∫ x, (x - a) ^ 2 ∂gaussianReal m v = (v : ℝ) + (m - a) ^ 2 := by
  have hx : Integrable (fun x => x) (gaussianReal m v) :=
    (memLp_id_gaussianReal (μ := m) (v := v) 1).integrable (by norm_num)
  have hcentered : ∫ x, (x - m) ^ 2 ∂gaussianReal m v = (v : ℝ) := by
    simpa only [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal]
      using (variance_fun_id_gaussianReal (μ := m) (v := v))
  have hdiff : Integrable (fun x => x - m) (gaussianReal m v) :=
    hx.sub (integrable_const m)
  have hsplit : (fun x : ℝ => (x - a) ^ 2) =
      fun x => (x - m) ^ 2 + 2 * (m - a) * (x - m) + (m - a) ^ 2 := by
    funext x
    ring
  rw [hsplit, integral_add, integral_add, hcentered, integral_const_mul,
    integral_sub hx (integrable_const m), integral_id_gaussianReal, integral_const, integral_const]
  · simp
  · exact shifted_gaussian_square_integrable m m v
  · exact hdiff.const_mul _
  · exact (shifted_gaussian_square_integrable m m v).add (hdiff.const_mul _)
  · exact integrable_const _

private lemma gaussian_llr_ae (mP mQ : ℝ) (vP vQ : ℝ≥0) (hP : vP ≠ 0) (hQ : vQ ≠ 0) :
    llr (gaussianReal mP vP) (gaussianReal mQ vQ) =ᵐ[gaussianReal mP vP]
      fun x => (Real.log (2 * Real.pi * (vQ : ℝ)) - Real.log (2 * Real.pi * (vP : ℝ))) / 2 +
        (x - mQ) ^ 2 / (2 * (vQ : ℝ)) - (x - mP) ^ 2 / (2 * (vP : ℝ)) := by
  have hp := gaussianReal_absolutelyContinuous mP hP
  have hq := gaussianReal_absolutelyContinuous mQ hQ
  have hpq := hp.trans (gaussianReal_absolutelyContinuous' mQ hQ)
  filter_upwards [llr_eq_log_density_sub_ae hp hq hpq, hp (rnDeriv_gaussianReal mP vP),
    hp (rnDeriv_gaussianReal mQ vQ)] with x hratio hpdfP hpdfQ
  rw [hratio, hpdfP, hpdfQ, toReal_gaussianPDF, toReal_gaussianPDF,
    log_gaussianPDFReal mP x vP hP, log_gaussianPDFReal mQ x vQ hQ]
  ring

/-- The finite, closed-form KL divergence between two nondegenerate univariate Gaussians. -/
theorem gaussian_kl_closed_form (mP mQ : ℝ) (vP vQ : ℝ≥0) (hP : vP ≠ 0) (hQ : vQ ≠ 0) :
    klDiv (gaussianReal mP vP) (gaussianReal mQ vQ) ≠ ∞ ∧
    (klDiv (gaussianReal mP vP) (gaussianReal mQ vQ)).toReal =
      ((vP : ℝ) / (vQ : ℝ) - 1 - Real.log ((vP : ℝ) / (vQ : ℝ))) / 2 +
      (mP - mQ) ^ 2 / (2 * (vQ : ℝ)) := by
  have hpq := (gaussianReal_absolutelyContinuous mP hP).trans
    (gaussianReal_absolutelyContinuous' mQ hQ)
  have hPpos : 0 < (vP : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hP)
  have hQpos : 0 < (vQ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hQ)
  let logConst := (Real.log (2 * Real.pi * (vQ : ℝ)) - Real.log (2 * Real.pi * (vP : ℝ))) / 2
  have hQint := (shifted_gaussian_square_integrable mP mQ vP).div_const (2 * (vQ : ℝ))
  have hPint := (shifted_gaussian_square_integrable mP mP vP).div_const (2 * (vP : ℝ))
  have hCint : Integrable (fun _ : ℝ => logConst) (gaussianReal mP vP) := integrable_const _
  have hllr := gaussian_llr_ae mP mQ vP vQ hP hQ
  refine ⟨klDiv_ne_top hpq (((hCint.add hQint).sub hPint).congr hllr.symm), ?_⟩
  rw [toReal_klDiv_of_measure_eq hpq (by simp), integral_congr_ae hllr]
  change (∫ x, logConst + (x - mQ) ^ 2 / (2 * (vQ : ℝ)) -
    (x - mP) ^ 2 / (2 * (vP : ℝ)) ∂gaussianReal mP vP) = _
  rw [integral_sub (f := fun x => logConst + (x - mQ) ^ 2 / (2 * (vQ : ℝ)))
    (hCint.add hQint) hPint, integral_add hCint hQint,
    integral_const, integral_div, integral_div, integral_shifted_gaussian_square,
    integral_shifted_gaussian_square]
  simp only [probReal_univ, one_smul, sub_self]
  have hcommon : 0 < 2 * Real.pi := by positivity
  have hlog : logConst = -Real.log ((vP : ℝ) / (vQ : ℝ)) / 2 := by
    dsimp [logConst]
    rw [Real.log_mul hcommon.ne' hQpos.ne', Real.log_mul hcommon.ne' hPpos.ne',
      Real.log_div hPpos.ne' hQpos.ne']
    ring
  rw [hlog]
  field_simp
  ring

private lemma condDistrib_of_independent_additive_noise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z ε : Ω → ℝ}
    (hZ : Measurable Z) (hε : Measurable ε) (hind : IndepFun Z ε P)
    {shift : ℝ → ℝ} (hshift : Measurable shift) :
    ∀ᵐ z ∂P.map Z,
      condDistrib (fun ω => shift (Z ω) + ε ω) Z P z =
        (P.map ε).map (fun e => shift z + e) := by
  let f : ℝ × ℝ → ℝ := fun p => shift p.1 + p.2
  have hf : Measurable f := by fun_prop
  let κ := ((Kernel.id : Kernel ℝ ℝ) ×ₖ Kernel.const ℝ (P.map ε)).map f
  have hκ (z : ℝ) : κ z = (P.map ε).map (fun e => shift z + e) := by
    dsimp only [κ]
    rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hf (by fun_prop)]
    rfl
  have hmap : P.map (fun ω => (Z ω, shift (Z ω) + ε ω)) = P.map Z ⊗ₘ κ := by
    have hpair : Measurable (fun p : ℝ × ℝ => (p.1, f p)) := by fun_prop
    rw [show (fun ω => (Z ω, shift (Z ω) + ε ω)) =
      (fun p : ℝ × ℝ => (p.1, f p)) ∘ (fun ω => (Z ω, ε ω)) from rfl]
    rw [← Measure.map_map hpair (hZ.prodMk hε), hind.map_prod_eq_prod_map_map
      hZ.aemeasurable hε.aemeasurable]
    ext s hs
    rw [Measure.map_apply hpair hs, Measure.prod_apply (hpair hs), Measure.compProd_apply hs]
    apply lintegral_congr
    intro z
    rw [hκ z, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
    rfl
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    hZ (by fun_prop) hmap] with z hz
  exact hz.trans (hκ z)

/-- SPIGM Assumption B.5 and FMSD Assumption C.15 yield the Gaussian marginal
and an almost-everywhere Gaussian conditional law for the mediator query.
At a fixed intervention and pre-treatment stratum, `M` is the interventional
mediator. -/
theorem mediator_gaussian_laws {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M ε : Ω → ℝ}
    (hM : Measurable M) (hε : Measurable ε) (hind : IndepFun M ε P)
    (f β μM : ℝ) (vM vY : ℝ≥0) (hMlaw : HasLaw M (gaussianReal μM vM) P)
    (hεlaw : HasLaw ε (gaussianReal 0 vY) P) :
    let Y := fun ω => f + β * M ω + ε ω
    P.map Y = gaussianReal (f + β * μM) ((β ^ 2).toNNReal * vM + vY) ∧
      ∀ᵐ m ∂P.map M, condDistrib Y M P m = gaussianReal (f + β * m) vY := by
  have hshift : Measurable (fun x : ℝ => f + β * x) := by fun_prop
  have hL := gaussianReal_const_add (gaussianReal_const_mul hMlaw β) f
  have hS := gaussianReal_add_gaussianReal_of_indepFun
    (hind.comp hshift measurable_id) hL hεlaw
  constructor
  · change P.map (((fun x => f + β * x) ∘ M) + (id ∘ ε)) = _
    rw [hS, add_zero, add_comm (β * μM) f]
    congr 2
    apply NNReal.eq
    push_cast
    rw [Real.coe_toNNReal _ (sq_nonneg β)]
  filter_upwards [condDistrib_of_independent_additive_noise hM hε hind hshift] with m hm
  rw [hm, hεlaw.map_eq, gaussianReal_map_const_add, zero_add]

/-- SPIGM Proposition 6.2 and FMSD Proposition C.17, the exact divergence
for the mediator Gaussian laws. -/
theorem proposition_6_2_mediator_kl (f β μM m : ℝ) (vM vY : ℝ≥0) (hY : vY ≠ 0) :
    let p := gaussianReal (f + β * μM) ((β ^ 2).toNNReal * vM + vY)
    let q := gaussianReal (f + β * m) vY
    let x := β ^ 2 * (vM : ℝ) / (vY : ℝ)
    klDiv p q ≠ ∞ ∧ (klDiv p q).toReal =
      (x - Real.log (1 + x)) / 2 + β ^ 2 * (μM - m) ^ 2 / (2 * (vY : ℝ)) := by
  have hp : ((β ^ 2).toNNReal * vM + vY) ≠ 0 := by positivity
  have hy : (vY : ℝ) ≠ 0 := by exact_mod_cast hY
  have hcoe : ((β ^ 2).toNNReal : ℝ) = β ^ 2 := Real.coe_toNNReal _ (sq_nonneg β)
  have ⟨hfin, hformula⟩ := gaussian_kl_closed_form (f + β * μM) (f + β * m) _ _ hp hY
  refine ⟨hfin, ?_⟩
  rw [hformula]
  push_cast
  rw [hcoe]
  have hratio : (β ^ 2 * (vM : ℝ) + (vY : ℝ)) / (vY : ℝ) =
      1 + β ^ 2 * (vM : ℝ) / (vY : ℝ) := by
    field_simp
    ring
  rw [hratio]
  ring

/-- The variance term alone separates the mediator laws for a relevant mediator. -/
theorem proposition_6_2_mediator_strict (f β μM m : ℝ) (vM vY : ℝ≥0)
    (hβ : β ≠ 0) (hM : vM ≠ 0) :
    0 < klDiv (gaussianReal (f + β * μM) ((β ^ 2).toNNReal * vM + vY))
      (gaussianReal (f + β * m) vY) := by
  have hβsq : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  have hvar : vY < (β ^ 2).toNNReal * vM + vY :=
    lt_add_of_pos_left vY (mul_pos (Real.toNNReal_pos.mpr hβsq) (pos_iff_ne_zero.mpr hM))
  apply pos_iff_ne_zero.mpr
  intro hzero
  have hEq := gaussianReal_ext_iff.mp (klDiv_eq_zero_iff.mp hzero)
  exact hvar.ne hEq.2.symm

/-- Conditional outcome variance for a collider as in Assumption B.6. -/
noncomputable def colliderVariance (β : ℝ) (vY vZ : ℝ≥0) : ℝ≥0 :=
  vY * vZ / ((β ^ 2).toNNReal * vY + vZ)

/-- Regression coefficient of the outcome on the collider as in Assumption B.6. -/
noncomputable def colliderSlope (β : ℝ) (vY vZ : ℝ≥0) : ℝ :=
  β * (vY : ℝ) / (β ^ 2 * (vY : ℝ) + (vZ : ℝ))

/-- SPIGM Assumption B.6 and FMSD Assumption C.16 yield the Gaussian marginal
and an almost-everywhere Gaussian conditional law. The regression residual and
the centered collider are jointly Gaussian with zero covariance, so they are
independent. -/
theorem collider_gaussian_laws {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ}
    (hU : Measurable U) (hV : Measurable V) (hind : IndepFun U V P)
    (f g β : ℝ) (vY vZ : ℝ≥0) (hZ : vZ ≠ 0)
    (hUlaw : HasLaw U (gaussianReal 0 vY) P) (hVlaw : HasLaw V (gaussianReal 0 vZ) P) :
    let Y := fun ω => f + U ω
    let Z := fun ω => g + β * Y ω + V ω
    let μZ := g + β * f
    P.map Y = gaussianReal f vY ∧
      ∀ᵐ z ∂P.map Z, condDistrib Y Z P z =
        gaussianReal (f + colliderSlope β vY vZ * (z - μZ)) (colliderVariance β vY vZ) := by
  let ρ := colliderSlope β vY vZ
  let c := 1 - ρ * β
  let R := fun ω => c * U ω + (-ρ) * V ω
  let Z₀ := fun ω => β * U ω + V ω
  let μZ := g + β * f
  let Z := fun ω => g + β * (f + U ω) + V ω
  have hR : Measurable R := by dsimp [R]; fun_prop
  have hZmeas : Measurable Z := by dsimp [Z]; fun_prop
  have hden : 0 < β ^ 2 * (vY : ℝ) + (vZ : ℝ) := by positivity
  have hUgauss : HasGaussianLaw U P := ⟨hU.aemeasurable, by rw [hUlaw.map_eq]; infer_instance⟩
  have hVgauss : HasGaussianLaw V P := ⟨hV.aemeasurable, by rw [hVlaw.map_eq]; infer_instance⟩
  have hjoint := hind.hasGaussianLaw hUgauss hVgauss
  let fst : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hZ₀R : HasGaussianLaw (fun ω => (Z₀ ω, R ω)) P :=
    hjoint.map_fun ((β • fst + snd).prod (c • fst + (-ρ) • snd))
  have hUm := hUgauss.memLp_two
  have hVm := hVgauss.memLp_two
  have hUV : cov[U, V; P] = 0 := hind.covariance_eq_zero hUm hVm
  have hVU : cov[V, U; P] = 0 := by rw [covariance_comm, hUV]
  have hUU : cov[U, U; P] = (vY : ℝ) := by
    rw [covariance_self hU.aemeasurable, hUlaw.variance_eq, variance_id_gaussianReal]
  have hVV : cov[V, V; P] = (vZ : ℝ) := by
    rw [covariance_self hV.aemeasurable, hVlaw.variance_eq, variance_id_gaussianReal]
  have hcov : cov[Z₀, R; P] = 0 := by
    change cov[(fun ω => β * U ω) + V, (fun ω => c * U ω) + (fun ω => -ρ * V ω); P] = 0
    rw [covariance_add_left (hUm.const_mul β) hVm ((hUm.const_mul c).add (hVm.const_mul (-ρ)))]
    rw [covariance_add_right (hUm.const_mul β) (hUm.const_mul c) (hVm.const_mul (-ρ)),
      covariance_add_right hVm (hUm.const_mul c) (hVm.const_mul (-ρ))]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hUU, hUV, hVU, hVV,
      mul_zero, add_zero, zero_add]
    dsimp [c, ρ, colliderSlope]
    field_simp
    ring
  have hZR : IndepFun Z R P := by
    have h := (hZ₀R.indepFun_of_covariance_eq_zero hcov).comp
      (by fun_prop : Measurable (fun z : ℝ => μZ + z)) measurable_id
    have hzeq : Z = (fun z => μZ + z) ∘ Z₀ := by
      funext ω
      dsimp [Z, μZ, Z₀]
      ring
    exact hzeq.symm ▸ h
  have hRV := gaussianReal_add_gaussianReal_of_indepFun
    (hind.comp (by fun_prop : Measurable (fun x => c * x))
      (by fun_prop : Measurable (fun x => -ρ * x)))
    (gaussianReal_const_mul hUlaw c) (gaussianReal_const_mul hVlaw (-ρ))
  have hRlaw : P.map R = gaussianReal 0 (colliderVariance β vY vZ) := by
    change P.map (((fun x => c * x) ∘ U) + ((fun x => -ρ * x) ∘ V)) = _
    rw [hRV, mul_zero, mul_zero, zero_add, gaussianReal_ext_iff]
    refine ⟨rfl, NNReal.eq ?_⟩
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, colliderVariance, NNReal.coe_div,
      Real.coe_toNNReal _ (sq_nonneg β)]
    dsimp [c, ρ, colliderSlope]
    field_simp
    ring
  have hshift : Measurable (fun z : ℝ => f + ρ * (z - μZ)) := by fun_prop
  have hYeq : (fun ω => f + U ω) = (fun ω => f + ρ * (Z ω - μZ) + R ω) := by
    funext ω
    dsimp [Z, μZ, R, c]
    ring
  constructor
  · simpa only [add_zero, zero_add] using (gaussianReal_const_add hUlaw f).map_eq
  change ∀ᵐ z ∂P.map Z, condDistrib (fun ω => f + U ω) Z P z =
    gaussianReal (f + ρ * (z - μZ)) (colliderVariance β vY vZ)
  rw [hYeq]
  filter_upwards [condDistrib_of_independent_additive_noise hZmeas hR hZR hshift] with z hz
  rw [hz, hRlaw, gaussianReal_map_const_add, zero_add]

private lemma colliderVariance_pos (β : ℝ) (vY vZ : ℝ≥0) (hY : vY ≠ 0) (hZ : vZ ≠ 0) :
    0 < colliderVariance β vY vZ := by
  unfold colliderVariance
  positivity

/-- SPIGM Proposition 6.3 and FMSD Proposition C.18, the exact divergence
for the collider Gaussian laws. -/
theorem proposition_6_3_collider_kl (f β μZ z : ℝ) (vY vZ : ℝ≥0)
    (hY : vY ≠ 0) (hZ : vZ ≠ 0) :
    let vQ := colliderVariance β vY vZ
    let ρ := colliderSlope β vY vZ
    let p := gaussianReal f vY
    let q := gaussianReal (f + ρ * (z - μZ)) vQ
    klDiv p q ≠ ∞ ∧ (klDiv p q).toReal =
      ((vY : ℝ) / (vQ : ℝ) - 1 - Real.log ((vY : ℝ) / (vQ : ℝ))) / 2 +
      ρ ^ 2 * (z - μZ) ^ 2 / (2 * (vQ : ℝ)) := by
  let vQ := colliderVariance β vY vZ
  let ρ := colliderSlope β vY vZ
  have ⟨hfin, hformula⟩ := gaussian_kl_closed_form f (f + ρ * (z - μZ)) vY vQ hY
    (colliderVariance_pos β vY vZ hY hZ).ne'
  refine ⟨hfin, ?_⟩
  change (klDiv (gaussianReal f vY) (gaussianReal (f + ρ * (z - μZ)) vQ)).toReal =
    ((vY : ℝ) / (vQ : ℝ) - 1 - Real.log ((vY : ℝ) / (vQ : ℝ))) / 2 +
      ρ ^ 2 * (z - μZ) ^ 2 / (2 * (vQ : ℝ))
  rw [hformula]
  ring

/-- A relevant collider strictly contracts the conditional variance. -/
theorem colliderVariance_lt (β : ℝ) (vY vZ : ℝ≥0) (hβ : β ≠ 0) (hY : vY ≠ 0)
    (hZ : vZ ≠ 0) : colliderVariance β vY vZ < vY := by
  have hy : 0 < vY := pos_iff_ne_zero.mpr hY
  have hden : 0 < (β ^ 2).toNNReal * vY + vZ := by positivity
  rw [colliderVariance, div_lt_iff₀ hden]
  exact mul_lt_mul_of_pos_left
    (lt_add_of_pos_left vZ (mul_pos (Real.toNNReal_pos.mpr (sq_pos_of_ne_zero hβ)) hy)) hy

/-- The variance term alone separates the collider laws when the outcome
enters the collider equation with nonzero coefficient. -/
theorem proposition_6_3_collider_strict (f β μZ z : ℝ) (vY vZ : ℝ≥0) (hβ : β ≠ 0)
    (hY : vY ≠ 0) (hZ : vZ ≠ 0) :
    0 < klDiv (gaussianReal f vY)
      (gaussianReal (f + colliderSlope β vY vZ * (z - μZ)) (colliderVariance β vY vZ)) := by
  apply pos_iff_ne_zero.mpr
  intro hzero
  have hEq := gaussianReal_ext_iff.mp (klDiv_eq_zero_iff.mp hzero)
  exact (colliderVariance_lt β vY vZ hβ hY hZ).ne hEq.2.symm

/-- With a zero outgoing mediator coefficient, the displayed Gaussian
conditional version agrees with the marginal at every query value. -/
theorem mediator_kl_zero_without_relevance (f μM m : ℝ) (vM vY : ℝ≥0) :
    klDiv (gaussianReal (f + 0 * μM) ((0 ^ 2 : ℝ).toNNReal * vM + vY))
      (gaussianReal (f + 0 * m) vY) = 0 := by
  apply klDiv_eq_zero_iff.mpr
  simp

/-- With a zero outcome-to-collider coefficient and positive collider noise
variance, the displayed Gaussian conditional version agrees with the marginal
at every query value. -/
theorem collider_kl_zero_without_relevance (f μZ z : ℝ) (vY vZ : ℝ≥0) (hZ : vZ ≠ 0) :
    klDiv (gaussianReal f vY)
      (gaussianReal (f + colliderSlope 0 vY vZ * (z - μZ)) (colliderVariance 0 vY vZ)) = 0 := by
  apply klDiv_eq_zero_iff.mpr
  simp [colliderVariance, colliderSlope, hZ]

/-- SPIGM Proposition 6.2 and FMSD Proposition C.17 for the actual conditional
law of the linear-Gaussian mediator SCM. -/
theorem mediator_scm_kl {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M ε : Ω → ℝ}
    (hM : Measurable M) (hε : Measurable ε) (hind : IndepFun M ε P)
    (f β μM : ℝ) (vM vY : ℝ≥0) (hMlaw : HasLaw M (gaussianReal μM vM) P)
    (hεlaw : HasLaw ε (gaussianReal 0 vY) P) (hβ : β ≠ 0) (hMv : vM ≠ 0) (hY : vY ≠ 0) :
    let Y := fun ω => f + β * M ω + ε ω
    let x := β ^ 2 * (vM : ℝ) / (vY : ℝ)
    ∀ᵐ m ∂P.map M,
      let d := klDiv (P.map Y) (condDistrib Y M P m)
      0 < d ∧ d ≠ ∞ ∧ d.toReal =
        (x - Real.log (1 + x)) / 2 + β ^ 2 * (μM - m) ^ 2 / (2 * (vY : ℝ)) := by
  have ⟨hYlaw, hQlaw⟩ := mediator_gaussian_laws hM hε hind f β μM vM vY hMlaw hεlaw
  dsimp only
  filter_upwards [hQlaw] with m hm
  rw [hYlaw, hm]
  exact ⟨proposition_6_2_mediator_strict f β μM m vM vY hβ hMv,
    proposition_6_2_mediator_kl f β μM m vM vY hY⟩

/-- SPIGM Proposition 6.3 and FMSD Proposition C.18 for the actual conditional
law of the linear-Gaussian collider SCM. -/
theorem collider_scm_kl {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ}
    (hU : Measurable U) (hV : Measurable V) (hind : IndepFun U V P)
    (f g β : ℝ) (vY vZ : ℝ≥0) (hUlaw : HasLaw U (gaussianReal 0 vY) P)
    (hVlaw : HasLaw V (gaussianReal 0 vZ) P) (hβ : β ≠ 0) (hY : vY ≠ 0) (hZ : vZ ≠ 0) :
    let Y := fun ω => f + U ω
    let Z := fun ω => g + β * Y ω + V ω
    let μZ := g + β * f
    let vQ := colliderVariance β vY vZ
    let ρ := colliderSlope β vY vZ
    ∀ᵐ z ∂P.map Z,
      let d := klDiv (P.map Y) (condDistrib Y Z P z)
      0 < d ∧ d ≠ ∞ ∧ d.toReal =
        ((vY : ℝ) / (vQ : ℝ) - 1 - Real.log ((vY : ℝ) / (vQ : ℝ))) / 2 +
        ρ ^ 2 * (z - μZ) ^ 2 / (2 * (vQ : ℝ)) := by
  have ⟨hYlaw, hQlaw⟩ := collider_gaussian_laws hU hV hind f g β vY vZ hZ hUlaw hVlaw
  dsimp only
  filter_upwards [hQlaw] with z hz
  rw [hYlaw, hz]
  exact ⟨proposition_6_3_collider_strict f β (g + β * f) z vY vZ hβ hY hZ,
    proposition_6_3_collider_kl f β (g + β * f) z vY vZ hY hZ⟩

end OpenCausalScienceAnalysis.Papers.HamEtAl2026CFMWorkshops.CFMQueryMisspecification
