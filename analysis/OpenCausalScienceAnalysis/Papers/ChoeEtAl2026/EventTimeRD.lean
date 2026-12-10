module
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Event-time regression discontinuity

Choe, Kwon, Kho, Lee and Lee, AJE (2026)
https://doi.org/10.1093/aje/kwag243
Exact statement source: the publisher's `Web_Material_kwag243.docx`, Appendix S8
(Propositions 1–2 and Lemmas 1–2), SHA-256
`42bf7b7d87c8fbe702d5c5f8838788f8047669c3265b0a46efe917f5a488134e`.
Appendix S9.2 states that RTTE is recorded in integer days.

All conditional means are in the cohort of eventual users. The Prop. 1
formalization takes these means as supplied versions and builds in sharp
assignment and consistency. Matching the untreated mean to its left limit
and the treated mean to its right limit suffices for the point contrast at
zero. The theorem connecting that contrast to the recorded support assumes
support points arbitrarily close to zero on each side. The Prop. 2
formalization uses a finite joint law with fixed support for the untreated
outcome and predetermined covariates, and gives the weak probability-law
formulation separately. The Lemma 2 proof uses shrinking windows with
nondegenerate Gram limits and vanishing weighted noise scores. Consistency
in probability follows when empirical Gram and score converge in probability
to the specified population moments on each side. The diagnostic
calculations cover the statistics and the distinction between window and
cutoff balance. Sampling calibration, robust bias-corrected confidence
intervals and the clinical effect estimates remain empirical and inferential
steps beyond the results formalized here.
-/

namespace OpenCausalScienceAnalysis.Papers.ChoeEtAl2026.EventTimeRD

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology BigOperators Matrix Matrix.Norms.Elementwise

/-- RTTE is the sampling date minus the first recorded prescription date. -/
def eventTime (sampling prescription : ℝ) : ℝ := sampling - prescription

/-- Appendix S8, Lemma 1: aligning individual dates gives the sharp cutoff. -/
theorem sharp_assignment (sampling prescription : ℝ) :
    0 ≤ eventTime sampling prescription ↔ prescription ≤ sampling :=
  sub_nonneg

/-- Sharp consistency, expressed at the conditional-mean level. -/
noncomputable def observedMean (untreated treated : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then untreated x else treated x

abbrev LeftLimit (f : ℝ → ℝ) (y : ℝ) : Prop :=
  Tendsto f (𝓝[<] (0 : ℝ)) (𝓝 y)

abbrev RightLimit (f : ℝ → ℝ) (y : ℝ) : Prop :=
  Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 y)

/-- Appendix S8, Proposition 1: the observable limits equal the relevant potential
outcome limits. Only the observed side of each potential outcome is needed for
this step. -/
theorem identification_limits {untreated treated : ℝ → ℝ} {m₀ m₁ : ℝ}
    (h₀ : LeftLimit untreated m₀) (h₁ : RightLimit treated m₁) :
    LeftLimit (observedMean untreated treated) m₀ ∧
      RightLimit (observedMean untreated treated) m₁ := by
  constructor
  · apply h₀.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Iio 0)] with x hx
    exact (ite_eq_left hx).symm
  · apply h₁.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
    exact (ite_eq_right (not_lt.mpr (le_of_lt hx))).symm

/-- One-sided continuity on each observed side suffices to identify the
point LATT as the difference of the observable limits. -/
theorem latt_identified_one_sided {untreated treated : ℝ → ℝ}
    (h₀ : ContinuousWithinAt untreated (Iio 0) 0)
    (h₁ : ContinuousWithinAt treated (Ioi 0) 0)
    {left right : ℝ} (hl : LeftLimit (observedMean untreated treated) left)
    (hr : RightLimit (observedMean untreated treated) right) :
    treated 0 - untreated 0 = right - left := by
  obtain ⟨hleft, hright⟩ := identification_limits h₀ h₁
  rw [tendsto_nhds_unique hleft hl, tendsto_nhds_unique hright hr]

/-- Continuous versions give the two-sided formulation in Appendix S8. -/
theorem latt_identified {untreated treated : ℝ → ℝ}
    (h₀ : ContinuousAt untreated 0) (h₁ : ContinuousAt treated 0)
    {left right : ℝ} (hl : LeftLimit (observedMean untreated treated) left)
    (hr : RightLimit (observedMean untreated treated) right) :
    treated 0 - untreated 0 = right - left :=
  latt_identified_one_sided h₀.continuousWithinAt h₁.continuousWithinAt hl hr

/-- A limit along an open side of zero is fixed by values on recorded support
that accumulates at zero from that side. Closure expresses the accumulation
condition because the open side excludes zero itself. -/
theorem limit_eq_on_accumulating_support {support side : Set ℝ} {f g : ℝ → ℝ}
    {a b : ℝ} (hAccum : 0 ∈ closure (support ∩ side)) (hAgree : EqOn f g support)
    (hf : Tendsto f (𝓝[side] (0 : ℝ)) (𝓝 a))
    (hg : Tendsto g (𝓝[side] (0 : ℝ)) (𝓝 b)) : a = b := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hAccum
  have hFilter : 𝓝[support ∩ side] (0 : ℝ) ≤ 𝓝[side] (0 : ℝ) :=
    nhdsWithin_mono 0 inter_subset_right
  have hEq : f =ᶠ[𝓝[support ∩ side] (0 : ℝ)] g := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := support ∩ side)] with x hx
    exact hAgree hx.1
  exact tendsto_nhds_unique ((hf.mono_left hFilter).congr' hEq) (hg.mono_left hFilter)

/-- Two models with the same observed means on sufficiently rich recorded
support have the same point LATT under the one-sided continuity conditions. -/
theorem latt_eq_on_accumulating_support {support : Set ℝ}
    {untreated₁ treated₁ untreated₂ treated₂ : ℝ → ℝ}
    (hLeft : 0 ∈ closure (support ∩ Iio 0))
    (hRight : 0 ∈ closure (support ∩ Ioi 0))
    (hAgree : EqOn (observedMean untreated₁ treated₁) (observedMean untreated₂ treated₂) support)
    (h₀₁ : ContinuousWithinAt untreated₁ (Iio 0) 0)
    (h₁₁ : ContinuousWithinAt treated₁ (Ioi 0) 0)
    (h₀₂ : ContinuousWithinAt untreated₂ (Iio 0) 0)
    (h₁₂ : ContinuousWithinAt treated₂ (Ioi 0) 0) :
    treated₁ 0 - untreated₁ 0 = treated₂ 0 - untreated₂ 0 := by
  obtain ⟨hl₁, hr₁⟩ := identification_limits h₀₁ h₁₁
  obtain ⟨hl₂, hr₂⟩ := identification_limits h₀₂ h₁₂
  rw [limit_eq_on_accumulating_support hLeft hAgree hl₁ hl₂,
    limit_eq_on_accumulating_support hRight hAgree hr₁ hr₂]

/-- The pair of side limits does not determine the value of an arbitrary
version at a probability-zero cutoff. -/
noncomputable def arbitraryAtZero (x : ℝ) : ℝ := if x = 0 then 1 else 0

theorem equal_side_limits_do_not_fix_cutoff_value :
    LeftLimit arbitraryAtZero 0 ∧ RightLimit arbitraryAtZero 0 ∧
      LeftLimit (observedMean arbitraryAtZero (fun _ => 0)) 0 ∧
      RightLimit (observedMean arbitraryAtZero (fun _ => 0)) 0 ∧
      (0 : ℝ) - arbitraryAtZero 0 ≠ 0 := by
  have hl : LeftLimit arbitraryAtZero 0 := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Iio 0)] with x hx
    exact (ite_eq_right (ne_of_lt hx)).symm
  have hr : RightLimit arbitraryAtZero 0 := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
    exact (ite_eq_right (ne_of_gt hx)).symm
  obtain ⟨hol, hor⟩ := identification_limits hl
    (show RightLimit (fun _ => 0) 0 from tendsto_const_nhds)
  exact ⟨hl, hr, hol, hor, by norm_num [arbitraryAtZero]⟩

/-- A continuous mean perturbation inside the interval between adjacent
recorded days. -/
noncomputable def gapBump (x : ℝ) : ℝ := max (1 - x ^ 2) 0

theorem gapBump_continuous : Continuous gapBump :=
  (continuous_const.sub (continuous_id.pow 2)).max continuous_const

/-- The continuous LATT at zero is not identified from a fixed integer-day
grid by continuity of the conditional means alone, even if same-day treated
observations are included. Both models here are deterministic conditional on
RTTE, so agreement of observed means is agreement of observed conditional
laws. The first has both potential outcomes zero. The second perturbs only
the untreated outcome by `gapBump`, which is continuous by
`gapBump_continuous`. -/
theorem integer_day_nonidentification :
    (∀ n : ℤ, observedMean (fun _ => 0) (fun _ => 0) (n : ℝ) =
      observedMean gapBump (fun _ => 0) (n : ℝ)) ∧
    (0 : ℝ) - (0 : ℝ) ≠ 0 - gapBump 0 := by
  constructor
  · intro n
    by_cases h : (n : ℝ) < 0
    · have hn : n < 0 := by exact_mod_cast h
      have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      rw [observedMean, ite_eq_left h, observedMean, ite_eq_left h, gapBump]
      exact (max_eq_right (by nlinarith [sq_nonneg ((n : ℝ) + 1)])).symm
    · simp [observedMean, h]
  · norm_num [gapBump]

section LocalPolynomial

/-- The design matrix of moments of rescaled time, with weights normalized
by the total active weight. -/
noncomputable def polynomialGram {m p : ℕ} (weight time : Fin m → ℝ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  fun i j => ∑ k, weight k * (time k ^ (i : ℕ) * time k ^ (j : ℕ))

/-- The right-hand side of the weighted least-squares normal equations. -/
noncomputable def polynomialScore {m p : ℕ} (weight time outcome : Fin m → ℝ) :
    Fin (p + 1) → ℝ :=
  fun i => ∑ k, weight k * time k ^ (i : ℕ) * outcome k

private theorem polynomial_bias_tendsto
    {sampleSize : ℕ → ℕ} {bandwidth : ℕ → ℝ}
    {weight time : ∀ n, Fin (sampleSize n) → ℝ} {μ : ℝ → ℝ} (power : ℕ)
    (hBandwidth : Tendsto bandwidth atTop (𝓝 0))
    (hμ : ContinuousAt μ 0)
    (hWeight : ∀ n k, 0 ≤ weight n k)
    (hNormalize : ∀ n, ∑ k, weight n k = 1)
    (hWindow : ∀ n k, weight n k ≠ 0 → |time n k| ≤ 1) :
    Tendsto
      (fun n => ∑ k, weight n k * time n k ^ power * (μ (bandwidth n * time n k) - μ 0))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  obtain ⟨δ, hδ, hNear⟩ := Metric.continuousAt_iff.mp hμ (ε / 2) (by linarith)
  filter_upwards [Metric.tendsto_nhds.mp hBandwidth δ hδ] with n hn
  rw [Real.dist_eq, sub_zero] at hn ⊢
  calc
    |∑ k, weight n k * time n k ^ power * (μ (bandwidth n * time n k) - μ 0)| ≤
        ∑ k, |weight n k * time n k ^ power * (μ (bandwidth n * time n k) - μ 0)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, weight n k * (ε / 2) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hw : weight n k = 0
      · simp [hw]
      · have hTime := hWindow n k hw
        have hDist : dist (bandwidth n * time n k) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) hTime).trans_lt hn
        have hMean : |μ (bandwidth n * time n k) - μ 0| ≤ ε / 2 :=
          (by simpa only [Real.dist_eq] using hNear hDist : _ < _).le
        have hPower : |time n k| ^ power ≤ 1 := pow_le_one₀ (abs_nonneg _) hTime
        rw [abs_mul, abs_mul, abs_of_nonneg (hWeight n k), abs_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_left (abs_nonneg _) hPower).trans hMean) (hWeight n k)
    _ = ε / 2 := by rw [← Finset.sum_mul, hNormalize, one_mul]
    _ < ε := by linarith

private theorem det_tendsto_entrywise
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℕ → Matrix ι ι ℝ} {G : Matrix ι ι ℝ}
    (h : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (G i j))) :
    Tendsto (fun n => (A n).det) atTop (𝓝 G.det) := by
  simp only [Matrix.det_apply']
  exact tendsto_finsetSum _ (fun σ _ =>
    tendsto_const_nhds.mul (tendsto_finsetProd _ (fun i _ => h (σ i) i)))

private theorem cramer_ratio_of_mulVec
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) (j : ι) (hd : A.det ≠ 0) :
    A.cramer (A *ᵥ v) j / A.det = v j := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hd
  rw [← Matrix.det_smul_inv_mulVec_eq_cramer _ _ hunit,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  change A.det * v j / A.det = v j
  field_simp

private theorem normal_equation_solution_tendsto
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℕ → Matrix ι ι ℝ} {G : Matrix ι ι ℝ}
    {score fit : ℕ → ι → ℝ} {target : ι → ℝ}
    (hGram : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (G i j)))
    (hInvertible : G.det ≠ 0)
    (hScore : ∀ i, Tendsto (fun n => score n i) atTop (𝓝 ((G *ᵥ target) i)))
    (hNormal : ∀ᶠ n in atTop, A n *ᵥ fit n = score n) :
    ∀ j, Tendsto (fun n => fit n j) atTop (𝓝 (target j)) := by
  intro j
  have hDet := det_tendsto_entrywise hGram
  have hNumerator :
      Tendsto (fun n => (A n).cramer (score n) j) atTop
        (𝓝 (G.cramer (G *ᵥ target) j)) := by
    simp only [Matrix.cramer_apply]
    apply det_tendsto_entrywise
    intro i k
    by_cases hkj : k = j
    · simpa only [Matrix.updateCol_apply, hkj, ite_eq_left] using hScore i
    · simpa [Matrix.updateCol_apply, hkj] using hGram i k
  have hRatio := hNumerator.div hDet hInvertible
  rw [cramer_ratio_of_mulVec G target j hInvertible] at hRatio
  apply hRatio.congr'
  have hEventually : ∀ᶠ n in atTop, (A n).det ≠ 0 :=
    hDet.eventually_ne hInvertible
  filter_upwards [hEventually, hNormal] with n hn hFit
  change (A n).cramer (score n) j / (A n).det = fit n j
  rw [← hFit]
  exact cramer_ratio_of_mulVec (A n) (fit n) j hn

/-- Appendix S8, Lemma 2: eventual weighted normal-equation solutions on a
given side converge to the cutoff conditional mean in their intercept.
The rescaled time is RTTE divided by the bandwidth. This is the sample-path
implication: the stochastic design and error model must deliver the stated
Gram and noise-score limits. A nonsingular limiting Gram excludes loss of
rank in the shrinking window. -/
theorem local_polynomial_intercept_tendsto
    {p : ℕ} {sampleSize : ℕ → ℕ} {bandwidth : ℕ → ℝ}
    {weight time error : ∀ n, Fin (sampleSize n) → ℝ} {μ : ℝ → ℝ}
    {G : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    {fit : ℕ → Fin (p + 1) → ℝ}
    (hBandwidth : Tendsto bandwidth atTop (𝓝 0))
    (hμ : ContinuousAt μ 0)
    (hWeight : ∀ n k, 0 ≤ weight n k)
    (hNormalize : ∀ n, ∑ k, weight n k = 1)
    (hWindow : ∀ n k, weight n k ≠ 0 → |time n k| ≤ 1)
    (hGram : ∀ i j, Tendsto (fun n => polynomialGram (weight n) (time n) i j)
      atTop (𝓝 (G i j)))
    (hInvertible : G.det ≠ 0)
    (hNoise : ∀ i : Fin (p + 1), Tendsto
      (fun n => polynomialScore (weight n) (time n) (error n) i) atTop (𝓝 0))
    (hNormal : ∀ᶠ n in atTop, polynomialGram (weight n) (time n) *ᵥ fit n =
      polynomialScore (weight n) (time n)
        (fun k => μ (bandwidth n * time n k) + error n k)) :
    Tendsto (fun n => fit n 0) atTop (𝓝 (μ 0)) := by
  let target : Fin (p + 1) → ℝ := Pi.single 0 (μ 0)
  have hScore :
      ∀ i, Tendsto (fun n => polynomialScore (weight n) (time n)
        (fun k => μ (bandwidth n * time n k) + error n k) i)
        atTop (𝓝 ((G *ᵥ target) i)) := by
    intro i
    have hConst : Tendsto (fun _ : ℕ => μ 0) atTop (𝓝 (μ 0)) := tendsto_const_nhds
    have hLimit := (((hGram i 0).mul hConst).add
      (polynomial_bias_tendsto (i : ℕ) hBandwidth hμ hWeight hNormalize hWindow)).add
        (hNoise i)
    have hTarget : (G *ᵥ target) i = G i 0 * μ 0 := by
      simp [target, Matrix.mulVec_single, Matrix.col_apply, mul_comm]
    rw [hTarget]
    simp only [add_zero] at hLimit
    apply hLimit.congr'
    refine Eventually.of_forall (fun n => ?_)
    simp only [polynomialGram, polynomialScore, Fin.val_zero, pow_zero, mul_one,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simpa [target] using
    normal_equation_solution_tendsto hGram hInvertible hScore hNormal 0

/-- A nonsingular population Gram matrix and joint convergence in probability
of the empirical Gram and score to the population moments imply coefficient
consistency. Normal equations are required on the nonsingular sample designs.
This works with random designs and does not assume almost-sure moment limits. -/
theorem normal_equations_consistent_in_probability
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype ι] [DecidableEq ι]
    {gram : ℕ → Ω → Matrix ι ι ℝ} {score fit : ℕ → Ω → ι → ℝ}
    {G : Matrix ι ι ℝ} {target : ι → ℝ}
    (hMoments : TendstoInMeasure P (fun n ω => (gram n ω, score n ω)) atTop
      (fun _ => (G, G *ᵥ target)))
    (hInvertible : G.det ≠ 0)
    (hMeasurable : ∀ n j, AEStronglyMeasurable (fun ω => fit n ω j) P)
    (hNormal : ∀ᵐ ω ∂P, ∀ n, (gram n ω).det ≠ 0 →
      gram n ω *ᵥ fit n ω = score n ω)
    (j : ι) : TendstoInMeasure P (fun n ω => fit n ω j) atTop (fun _ => target j) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, _, hAESubseq⟩ := (hMoments.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, tendstoInMeasure_iff_dist.mp
    (tendstoInMeasure_of_tendsto_ae (fun k => hMeasurable (ns (ms k)) j) ?_) ε hε⟩
  filter_upwards [hAESubseq, hNormal] with ω hω hEq
  have hEntry (a b : ι) : Continuous (fun x : Matrix ι ι ℝ × (ι → ℝ) => x.1 a b) := by
    change Continuous (fun x : (ι → ι → ℝ) × (ι → ℝ) => x.1 a b)
    exact (continuous_apply b).comp ((continuous_apply a).comp continuous_fst)
  have hg (a b : ι) : Tendsto (fun k => gram (ns (ms k)) ω a b) atTop (𝓝 (G a b)) :=
    (hEntry a b).continuousAt.tendsto.comp hω
  have hs (a : ι) : Tendsto (fun k => score (ns (ms k)) ω a) atTop (𝓝 ((G *ᵥ target) a)) :=
    ((continuous_apply a).comp continuous_snd).continuousAt.tendsto.comp hω
  have hEventually : ∀ᶠ k in atTop, (gram (ns (ms k)) ω).det ≠ 0 :=
    (det_tendsto_entrywise hg).eventually_ne hInvertible
  have hNormalSubseq : ∀ᶠ k in atTop,
      gram (ns (ms k)) ω *ᵥ fit (ns (ms k)) ω = score (ns (ms k)) ω := by
    filter_upwards [hEventually] with k hk
    exact hEq (ns (ms k)) hk
  exact normal_equation_solution_tendsto hg hInvertible hs hNormalSubseq j

/-- If all active observations occur exactly at day zero, the Gram matrix
for polynomial degree at least one is singular. -/
theorem cutoff_mass_only_gram_singular {m p : ℕ} (weight time : Fin m → ℝ)
    (hTime : ∀ k, weight k ≠ 0 → time k = 0) :
    (polynomialGram (p := p + 1) weight time).det = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero 1
  intro i
  unfold polynomialGram
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : weight k = 0
  · simp [hk]
  · simp [hTime k hk]

end LocalPolynomial

/-- Subtract the two fitted intercepts, using the untreated mean on the left
and treated mean on the right. Each intercept limit can be supplied by
the one-sided design theorem above. -/
theorem local_polynomial_latt_tendsto {left right : ℕ → ℝ} {μ₀ μ₁ : ℝ}
    (hLeft : Tendsto left atTop (𝓝 μ₀)) (hRight : Tendsto right atTop (𝓝 μ₁)) :
    Tendsto (fun n => right n - left n) atTop (𝓝 (μ₁ - μ₀)) :=
  hRight.sub hLeft

/-- Consistency in probability transfers from the two fitted intercepts
to their difference, even when the fits are dependent. -/
theorem latt_consistent_in_probability {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {left right : ℕ → Ω → ℝ} {μ₀ μ₁ : ℝ}
    (hLeft : TendstoInMeasure P left atTop (fun _ => μ₀))
    (hRight : TendstoInMeasure P right atTop (fun _ => μ₁)) :
    TendstoInMeasure P (fun n ω => right n ω - left n ω) atTop (fun _ => μ₁ - μ₀) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hHalf : 0 < ε / 2 := by linarith
  have hLeftHalf := tendstoInMeasure_iff_dist.mp hLeft (ε / 2) hHalf
  have hRightHalf := tendstoInMeasure_iff_dist.mp hRight (ε / 2) hHalf
  have hSum := hLeftHalf.add hRightHalf
  simp only [zero_add] at hSum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    (fun _ => zero_le) (fun n => ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  change ε ≤ dist (right n ω - left n ω) (μ₁ - μ₀) at hω
  change ε / 2 ≤ dist (left n ω) μ₀ ∨ ε / 2 ≤ dist (right n ω) μ₁
  by_contra h
  push Not at h
  rw [Real.dist_eq] at hω
  rw [Real.dist_eq, Real.dist_eq] at h
  have htriangle := abs_sub (right n ω - μ₁) (left n ω - μ₀)
  have hSub : right n ω - left n ω - (μ₁ - μ₀) =
      (right n ω - μ₁) - (left n ω - μ₀) := by ring
  rw [hSub] at hω
  linarith [h.1, h.2]

/-- With integer-day RTTE and the same-day observations excluded, any
bandwidth tending to zero eventually contains no recorded day on either
side. Increasing sample size cannot restore support in this window. -/
theorem integer_day_shrinking_window_eventually_empty
    {bandwidth : ℕ → ℝ} (hBandwidth : Tendsto bandwidth atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ day : ℤ, day ≠ 0 → ¬ |(day : ℝ)| ≤ bandwidth n := by
  filter_upwards [hBandwidth.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with n hn
  intro day hday hWindow
  have hinteger : 1 ≤ |day| := by
    have : 0 < |day| := abs_pos.mpr hday
    omega
  have hone : (1 : ℝ) ≤ |(day : ℝ)| := by exact_mod_cast hinteger
  exact (not_le_of_gt hn) (hone.trans hWindow)

section Covariates

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

/-- Finite conditional joint law of an untreated outcome and predetermined
covariates, with normalized nonnegative atom masses. -/
structure JointLaw (Y Z : Type*) [Fintype Y] [Fintype Z] where
  mass : ℝ → Y → Z → ℝ
  nonnegative : ∀ x y z, 0 ≤ mass x y z
  normalized : ∀ x, ∑ z, ∑ y, mass x y z = 1

/-- CDF of an observed coordinate obtained by marginalization. -/
noncomputable def covariateCDF (law : JointLaw Y Z) (value : Z → ℝ)
    (threshold x : ℝ) : ℝ :=
  open Classical in
  ∑ z ∈ Finset.univ.filter (fun z => value z ≤ threshold), ∑ y, law.mass x y z

/-- Finite-support case of Appendix S8, Proposition 2: continuity of the
joint law entails continuity of the CDF at every threshold. -/
theorem covariateCDF_continuous (law : JointLaw Y Z) (value : Z → ℝ)
    (threshold : ℝ) (h : ∀ y z, ContinuousAt (fun x => law.mass x y z) 0) :
    ContinuousAt (covariateCDF law value threshold) 0 := by
  classical
  unfold covariateCDF
  exact tendsto_finsetSum _ (fun z _ => tendsto_finsetSum _ (fun y _ => h y z))

/-- Distinct one-sided CDF limits contradict joint mass continuity. -/
theorem covariate_jump_falsifies_joint_continuity
    (law : JointLaw Y Z) (value : Z → ℝ) (threshold : ℝ) {left right : ℝ}
    (hl : LeftLimit (covariateCDF law value threshold) left)
    (hr : RightLimit (covariateCDF law value threshold) right) (hne : left ≠ right) :
    ¬ ∀ y z, ContinuousAt (fun x => law.mass x y z) 0 := by
  intro h
  have hc := covariateCDF_continuous law value threshold h
  exact hne ((tendsto_nhds_unique hl hc.continuousWithinAt).trans
    (tendsto_nhds_unique hc.continuousWithinAt hr))

/-- Conditional expectation of the untreated potential outcome under this law. -/
noncomputable def untreatedMean (law : JointLaw Y Z) (value : Y → ℝ) (x : ℝ) : ℝ :=
  ∑ z, ∑ y, law.mass x y z * value y

end Covariates

/-- Synthetic law with fixed potential outcomes and a predetermined binary
covariate whose strata lie on opposite sides of the cutoff. Its covariate can
encode a fixed cohort stratum determining the sign of the sampling time. -/
noncomputable def sortingLaw : JointLaw Unit Bool where
  mass x _ z := if z = decide (0 ≤ x) then 1 else 0
  nonnegative x y z := by split <;> norm_num
  normalized x := by
    have h : (decide (0 ≤ x) : Bool) = false ∨ (decide (0 ≤ x) : Bool) = true :=
      (Bool.eq_false_or_eq_true _).symm
    rcases h with h | h <;> simp [h]

noncomputable def binaryValue (z : Bool) : ℝ := if z then 1 else 0

/-- The mean of Y(0) is constantly zero and Y(1) can be constantly one, yet
the predetermined covariate's CDF has unequal limits at threshold 0. -/
theorem mean_continuity_does_not_imply_covariate_balance :
    ContinuousAt (untreatedMean sortingLaw (fun _ => 0)) 0 ∧
    ContinuousAt (fun _ : ℝ => (1 : ℝ)) 0 ∧
    LeftLimit (covariateCDF sortingLaw binaryValue 0) 1 ∧
    RightLimit (covariateCDF sortingLaw binaryValue 0) 0 := by
  have hc : untreatedMean sortingLaw (fun _ => 0) = fun _ => 0 := by
    funext x
    simp [untreatedMean]
  have hf : Finset.univ.filter (fun z : Bool => binaryValue z ≤ 0) = {false} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    cases z <;> norm_num [binaryValue]
  refine ⟨by rw [hc]; exact continuousAt_const, continuousAt_const, ?_, ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Iio 0)] with x hx
    have ht : decide (0 ≤ x) = false := decide_eq_false (not_le_of_gt hx)
    simp only [covariateCDF, hf]
    simp [sortingLaw, ht]
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
    have ht : decide (0 ≤ x) = true := decide_eq_true (le_of_lt hx)
    simp only [covariateCDF, hf]
    simp [sortingLaw, ht]

/-- The measured covariate is constant while the latent untreated-outcome
strata sort on the sign of RTTE. -/
noncomputable def hiddenSortingLaw : JointLaw Bool Unit where
  mass x y _ := if y = decide (0 ≤ x) then 1 else 0
  nonnegative x y z := by split <;> norm_num
  normalized x := by
    rcases Bool.eq_false_or_eq_true (decide (0 ≤ x)) with h | h <;> simp [h]

/-- The measured covariate is balanced at every RTTE, while the untreated mean
jumps. Choosing the treated potential outcome equal to the untreated one gives
a model in which the observed jump is due to sorting and the effect is zero.
The theorem verifies balance and the untreated-mean discontinuity. -/
theorem covariate_balance_does_not_imply_mean_continuity :
    (∀ t x, covariateCDF hiddenSortingLaw (fun _ => 0) t x =
      covariateCDF hiddenSortingLaw (fun _ => 0) t 0) ∧
    LeftLimit (untreatedMean hiddenSortingLaw binaryValue) 0 ∧
    RightLimit (untreatedMean hiddenSortingLaw binaryValue) 1 ∧
    ¬ ContinuousAt (untreatedMean hiddenSortingLaw binaryValue) 0 := by
  classical
  have hleft : LeftLimit (untreatedMean hiddenSortingLaw binaryValue) 0 := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Iio 0)] with x hx
    have ht : decide (0 ≤ x) = false := decide_eq_false (not_le_of_gt hx)
    simp [untreatedMean, hiddenSortingLaw, binaryValue, ht]
  have hright : RightLimit (untreatedMean hiddenSortingLaw binaryValue) 1 := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
    have ht : decide (0 ≤ x) = true := decide_eq_true (le_of_lt hx)
    simp [untreatedMean, hiddenSortingLaw, binaryValue, ht]
  refine ⟨?_, hleft, hright, ?_⟩
  · intro t x
    by_cases ht : 0 ≤ t
    · unfold covariateCDF
      simp only [ht, Finset.filter_true, hiddenSortingLaw.normalized]
    · simp [covariateCDF, ht]
  · intro hc
    have h := (tendsto_nhds_unique hleft hc.continuousWithinAt).trans
      (tendsto_nhds_unique hc.continuousWithinAt hright)
    exact zero_ne_one h

/-! Weak convergence form of the distributional diagnostic. -/

theorem covariate_marginal_weak_continuous
    (joint : ℝ → ProbabilityMeasure (ℝ × ℝ))
    (hJoint : ContinuousAt joint 0) :
    ContinuousAt (fun x => (joint x).map Prod.snd) 0 :=
  (ProbabilityMeasure.continuous_map continuous_snd).continuousAt.comp hJoint

theorem covariate_cdf_limits_atom_free
    (joint : ℝ → ProbabilityMeasure (ℝ × ℝ)) (threshold : ℝ)
    (hJoint : ContinuousAt joint 0)
    (hAtom : ((joint 0).map Prod.snd) {threshold} = 0) :
    Tendsto (fun x => ((joint x).map Prod.snd) (Iic threshold))
        (𝓝[<] (0 : ℝ)) (𝓝 (((joint 0).map Prod.snd) (Iic threshold))) ∧
      Tendsto (fun x => ((joint x).map Prod.snd) (Iic threshold))
        (𝓝[>] (0 : ℝ)) (𝓝 (((joint 0).map Prod.snd) (Iic threshold))) := by
  have h := (covariate_marginal_weak_continuous joint hJoint).tendsto
  have hCDF := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto h
    (E := Iic threshold) (by simpa only [frontier_Iic] using hAtom)
  exact ⟨hCDF.mono_left nhdsWithin_le_nhds, hCDF.mono_left nhdsWithin_le_nhds⟩

/-- A locally constant conditional law, as under the stated form of local
randomization, gives equal limits for every covariate event. This conclusion
also covers a threshold carrying positive probability. -/
theorem locally_constant_design_covariate_balance
    (joint : ℝ → ProbabilityMeasure (ℝ × ℝ)) (event : Set ℝ)
    (hRandomization : ∀ᶠ x in 𝓝 0, joint x = joint 0) :
    Tendsto (fun x => ((joint x).map Prod.snd) event)
        (𝓝[<] (0 : ℝ)) (𝓝 (((joint 0).map Prod.snd) event)) ∧
      Tendsto (fun x => ((joint x).map Prod.snd) event)
        (𝓝[>] (0 : ℝ)) (𝓝 (((joint 0).map Prod.snd) event)) := by
  have h : Tendsto (fun x => ((joint x).map Prod.snd) event)
      (𝓝 0) (𝓝 (((joint 0).map Prod.snd) event)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hRandomization] with x hx
    rw [hx]
  exact ⟨h.mono_left nhdsWithin_le_nhds, h.mono_left nhdsWithin_le_nhds⟩

/-- Kolmogorov–Smirnov distance between real-valued empirical CDFs. -/
noncomputable def ksDistance (F G : ℝ → ℝ) : ℝ := sSup (range (fun t => |F t - G t|))

theorem ks_distance_zero_iff {F G : ℝ → ℝ}
    (hF : ∀ t, F t ∈ Icc (0 : ℝ) 1) (hG : ∀ t, G t ∈ Icc (0 : ℝ) 1) :
    ksDistance F G = 0 ↔ F = G := by
  constructor
  · intro h
    have hb : BddAbove (range (fun t => |F t - G t|)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨t, rfl⟩
      obtain ⟨hf₀, hf₁⟩ := hF t
      obtain ⟨hg₀, hg₁⟩ := hG t
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    ext t
    have ht : |F t - G t| ≤ ksDistance F G := le_csSup hb ⟨t, rfl⟩
    rw [h] at ht
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ht (abs_nonneg _)))
  · rintro rfl
    simp [ksDistance]

/-- Pearson's statistic with strictly positive expected cell counts. -/
noncomputable def pearsonStatistic {Cell : Type*} [Fintype Cell]
    (observed expected : Cell → ℝ) : ℝ :=
  ∑ cell, (observed cell - expected cell) ^ 2 / expected cell

theorem pearson_statistic_zero_iff {Cell : Type*} [Fintype Cell]
    {observed expected : Cell → ℝ} (hExpected : ∀ c, 0 < expected c) :
    pearsonStatistic observed expected = 0 ↔ observed = expected := by
  classical
  constructor
  · intro h
    ext c
    have hTerm : ∀ k, 0 ≤ (observed k - expected k) ^ 2 / expected k :=
      fun k => div_nonneg (sq_nonneg _) (hExpected k).le
    have hBound : (observed c - expected c) ^ 2 / expected c ≤
        pearsonStatistic observed expected :=
      Finset.single_le_sum (fun k _ => hTerm k) (Finset.mem_univ c)
    rw [h] at hBound
    have hZero := le_antisymm hBound (hTerm c)
    have hSquare := (div_eq_zero_iff.mp hZero).resolve_right (ne_of_gt (hExpected c))
    exact sub_eq_zero.mp (mul_self_eq_zero.mp (by simpa [pow_two] using hSquare))
  · rintro rfl
    simp [pearsonStatistic]

/-- A CDF threshold in a binary covariate law, with positive unit mass at
value 0 around the cutoff. A far negative stratum instead has value 1. -/
noncomputable def locallyBalancedCDF (x : ℝ) : ℝ := if x < -1 / 2 then 0 else 1

/-- A finite window aggregates distinct running-variable values. It can
therefore detect a difference where there is no discontinuity at zero.
The displayed averages use two equally likely strata on each side. -/
theorem window_gap_without_cutoff_gap :
    Tendsto locallyBalancedCDF (𝓝[<] (0 : ℝ)) (𝓝 1) ∧
      Tendsto locallyBalancedCDF (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      (locallyBalancedCDF (-1) + locallyBalancedCDF (-1 / 4)) / 2 ≠
        (locallyBalancedCDF (1 / 4) + locallyBalancedCDF 1) / 2 := by
  have h : Tendsto locallyBalancedCDF (𝓝 0) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioi_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num)] with x hx
    exact (ite_eq_right (not_lt_of_ge (le_of_lt hx))).symm
  exact ⟨h.mono_left nhdsWithin_le_nhds, h.mono_left nhdsWithin_le_nhds,
    by norm_num [locallyBalancedCDF]⟩

/-- Probability of binary covariate value 0 in the cancellation example. -/
noncomputable def cancellingWindowCDF (x : ℝ) : ℝ :=
  if x < -1 / 2 then 0 else if x < 0 then 1 else if x < 1 / 2 then 0 else 1

/-- Conversely, the binary covariate has identical distributions in the two
two-stratum windows even though its cutoff CDF limits are different. -/
theorem cutoff_gap_without_window_gap :
    Tendsto cancellingWindowCDF (𝓝[<] (0 : ℝ)) (𝓝 1) ∧
      Tendsto cancellingWindowCDF (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      (cancellingWindowCDF (-1) + cancellingWindowCDF (-1 / 4)) / 2 =
        (cancellingWindowCDF (1 / 4) + cancellingWindowCDF 1) / 2 := by
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Iio 0),
      nhdsWithin_le_nhds (Ioi_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num))] with x hx hx'
    have hl : x < 0 := hx
    have hu : ¬ x < -1 / 2 := not_lt_of_ge (le_of_lt hx')
    simp [cancellingWindowCDF, hl, hu]
  · constructor
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with x hx hx'
      have hpos : 0 < x := hx
      have hl : ¬ x < 0 := not_lt_of_ge (le_of_lt hpos)
      have hu : ¬ x < -1 / 2 := by linarith
      have hhalf : x < 1 / 2 := hx'
      simp only [cancellingWindowCDF, ite_eq_right hu, ite_eq_right hl, ite_eq_left hhalf]
    · norm_num [cancellingWindowCDF]

end

end OpenCausalScienceAnalysis.Papers.ChoeEtAl2026.EventTimeRD
