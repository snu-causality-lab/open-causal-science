import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Arno et al. (ICML 2026), Theorems 5.1 and 5.2 for real-valued outcomes
and finitely many covariate strata. Conditional population means of the
AIPW score determine the unclipped logistic risk, which is affine in its label.
https://proceedings.mlr.press/v306/arno26a.html
-/

open scoped BigOperators
open Filter Topology

namespace OpenCausalScienceAnalysis.Estimation.RankLearner

noncomputable section

structure Nuisance where
  mu0 : ℝ
  mu1 : ℝ
  propensity : ℝ

def Nuisance.effect (η : Nuisance) : ℝ := η.mu1 - η.mu0

def nuisanceLine (truth direction : Nuisance) (s : ℝ) : Nuisance :=
  ⟨truth.mu0 + s * direction.mu0, truth.mu1 + s * direction.mu1,
    truth.propensity + s * direction.propensity⟩

@[simp] theorem nuisanceLine_zero (truth direction : Nuisance) :
    nuisanceLine truth direction 0 = truth := by
  cases truth
  simp [nuisanceLine]

/-- Eq. (15) averaged over treatment and outcome at one covariate value.
Truth supplies the actual arm probabilities and conditional outcome means. -/
def drMean (truth working : Nuisance) : ℝ :=
  working.effect + truth.propensity * (truth.mu1 - working.mu1) / working.propensity -
    (1 - truth.propensity) * (truth.mu0 - working.mu0) / (1 - working.propensity)

@[simp] theorem dr_mean_true (truth : Nuisance) : drMean truth truth = truth.effect := by
  simp [drMean]

/-- The exact conditional AIPW bias is a product of nuisance errors. -/
theorem dr_mean_bias (truth working : Nuisance) (lo : 0 < working.propensity)
    (hi : working.propensity < 1) :
    drMean truth working - truth.effect =
      (working.propensity - truth.propensity) *
        ((working.mu1 - truth.mu1) / working.propensity +
          (working.mu0 - truth.mu0) / (1 - working.propensity)) := by
  unfold drMean Nuisance.effect
  field_simp [ne_of_gt lo, sub_ne_zero.mpr (ne_of_gt hi)]
  ring

/-- Conditional AIPW mean has zero derivative in every joint nuisance direction. -/
theorem dr_mean_hasDerivAt (truth direction : Nuisance) (lo : 0 < truth.propensity)
    (hi : truth.propensity < 1) :
    HasDerivAt (fun s => drMean truth (nuisanceLine truth direction s)) 0 0 := by
  let m0 := fun s : ℝ => truth.mu0 + s * direction.mu0
  let m1 := fun s : ℝ => truth.mu1 + s * direction.mu1
  let e := fun s : ℝ => truth.propensity + s * direction.propensity
  have h0 : HasDerivAt m0 direction.mu0 0 := by
    simpa [m0] using ((hasDerivAt_id (0 : ℝ)).mul_const direction.mu0).const_add truth.mu0
  have h1 : HasDerivAt m1 direction.mu1 0 := by
    simpa [m1] using ((hasDerivAt_id (0 : ℝ)).mul_const direction.mu1).const_add truth.mu1
  have he : HasDerivAt e direction.propensity 0 := by
    simpa [e] using ((hasDerivAt_id (0 : ℝ)).mul_const direction.propensity).const_add truth.propensity
  have treated := ((h1.const_sub truth.mu1).const_mul truth.propensity).div he
    (by simpa [e] using ne_of_gt lo)
  have control := ((h0.const_sub truth.mu0).const_mul (1 - truth.propensity)).div
    (he.const_sub 1) (by simpa [e] using sub_ne_zero.mpr (ne_of_gt hi))
  convert ((h1.sub h0).add treated).sub control using 1
  · rfl
  · simp [m0, m1, e]
    field_simp [ne_of_gt lo, sub_ne_zero.mpr (ne_of_gt hi)]
    ring

/-- Conditional mean of the unclipped pseudo label, Eqs. (12)–(15). -/
def correctedMean (kappa plug dr : ℝ) : ℝ :=
  let soft := Real.sigmoid (plug / kappa)
  soft + soft * (1 - soft) / kappa * (dr - plug)

@[simp] theorem corrected_mean_at_truth (kappa contrast : ℝ) :
    correctedMean kappa contrast contrast = Real.sigmoid (contrast / kappa) := by
  simp [correctedMean]

/-- The derivative of the soft target cancels the derivative of the correction. -/
theorem corrected_mean_hasDerivAt (kappa contrast slope : ℝ) (dr : ℝ → ℝ)
    (dr0 : dr 0 = contrast) (hd : HasDerivAt dr 0 0) :
    HasDerivAt (fun s => correctedMean kappa (contrast + s * slope) (dr s)) 0 0 := by
  let plug := fun s : ℝ => contrast + s * slope
  let soft := fun s : ℝ => Real.sigmoid (plug s / kappa)
  have hp : HasDerivAt plug slope 0 := by
    simpa [plug] using ((hasDerivAt_id (0 : ℝ)).mul_const slope).const_add contrast
  have hs' := (Real.hasDerivAt_sigmoid (plug 0 / kappa)).comp
    (h := fun s : ℝ => plug s / kappa) 0 (hp.div_const kappa)
  have hs : HasDerivAt soft (soft 0 * (1 - soft 0) * (slope / kappa)) 0 := hs'
  have hw := (hs.mul (hs.const_sub 1)).div_const kappa
  convert hs.add (hw.mul (hd.sub hp)) using 1
  · rfl
  · simp [plug, dr0]
    ring

def pairMeanAlong (kappa : ℝ) (left right dLeft dRight : Nuisance) (s : ℝ) : ℝ :=
  let leftPath := nuisanceLine left dLeft s
  let rightPath := nuisanceLine right dRight s
  correctedMean kappa (leftPath.effect - rightPath.effect)
    (drMean left leftPath - drMean right rightPath)

theorem pair_mean_hasDerivAt (kappa : ℝ) (left right dLeft dRight : Nuisance)
    (leftLo : 0 < left.propensity) (leftHi : left.propensity < 1)
    (rightLo : 0 < right.propensity) (rightHi : right.propensity < 1) :
    HasDerivAt (pairMeanAlong kappa left right dLeft dRight) 0 0 := by
  let dr := fun s => drMean left (nuisanceLine left dLeft s) -
    drMean right (nuisanceLine right dRight s)
  have hd : HasDerivAt dr 0 0 := by
    have h := (dr_mean_hasDerivAt left dLeft leftLo leftHi).sub
      (dr_mean_hasDerivAt right dRight rightLo rightHi)
    rw [sub_zero] at h
    exact h
  have h :=
    corrected_mean_hasDerivAt kappa (left.effect - right.effect) (dLeft.effect - dRight.effect)
      dr (by simp [dr]) hd
  have contrast (s : ℝ) :
      (nuisanceLine left dLeft s).effect - (nuisanceLine right dRight s).effect =
        left.effect - right.effect + s * (dLeft.effect - dRight.effect) := by
    simp [nuisanceLine, Nuisance.effect]
    ring
  have eq : pairMeanAlong kappa left right dLeft dRight =
      fun s => correctedMean kappa (left.effect - right.effect + s * (dLeft.effect - dRight.effect))
        (dr s) := by
    funext s
    simp only [pairMeanAlong, contrast, dr]
  rw [eq]
  exact h

/-- Binary logistic loss in logit form. Affinity in the label also holds
when the unclipped label falls outside the interval [0,1]. -/
def logitLoss (margin label : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-margin)) + (1 - label) * margin

theorem logit_loss_hasDerivAt (margin label : ℝ) :
    HasDerivAt (fun z => logitLoss z label) (Real.sigmoid margin - label) margin := by
  have h := ((hasDerivAt_id margin).neg.exp).const_add 1
  have hlog := h.log (show 1 + Real.exp (-margin) ≠ 0 by positivity)
  have hlin := (hasDerivAt_id margin).const_mul (1 - label)
  convert hlog.add hlin using 1
  · rfl
  · simp only [Real.sigmoid_def, Pi.neg_apply, id_eq, mul_neg, mul_one]
    field_simp
    ring

private theorem logit_direction_hasDerivAt (margin direction label : ℝ) :
    HasDerivAt (fun u => logitLoss (margin + u * direction) label)
      ((Real.sigmoid margin - label) * direction) 0 := by
  have hm : HasDerivAt (fun u : ℝ => margin + u * direction) direction 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const direction).const_add margin
  have h := (logit_loss_hasDerivAt (margin + 0 * direction) label).comp
    (h := fun u : ℝ => margin + u * direction) 0 hm
  simpa only [Function.comp_def, zero_mul, add_zero] using h

private theorem logit_direction_derivative (margin direction label : ℝ) :
    deriv (fun u => logitLoss (margin + u * direction) label) 0 =
      (Real.sigmoid margin - label) * direction :=
  (logit_direction_hasDerivAt margin direction label).deriv

/-- Theorem 5.1 per pair, for the actual directional derivative of logistic
risk in a scoring direction and any simultaneous nuisance perturbation. -/
theorem mixed_pair_derivative_zero (kappa margin direction : ℝ)
    (left right dLeft dRight : Nuisance)
    (leftLo : 0 < left.propensity) (leftHi : left.propensity < 1)
    (rightLo : 0 < right.propensity) (rightHi : right.propensity < 1) :
    HasDerivAt (fun s => deriv
      (fun u => logitLoss (margin + u * direction) (pairMeanAlong kappa left right dLeft dRight s))
      0) 0 0 := by
  have hd := pair_mean_hasDerivAt kappa left right dLeft dRight leftLo leftHi rightLo rightHi
  simp only [logit_direction_derivative]
  simpa using (((hasDerivAt_const (0 : ℝ) (Real.sigmoid margin)).sub hd).mul_const direction)

theorem logit_loss_strict_at_target (targetMargin other : ℝ) (different : other ≠ targetMargin) :
    logitLoss targetMargin (Real.sigmoid targetMargin) <
      logitLoss other (Real.sigmoid targetMargin) := by
  let loss := fun z => logitLoss z (Real.sigmoid targetMargin)
  have dl (z : ℝ) : deriv loss z = Real.sigmoid z - Real.sigmoid targetMargin :=
    (logit_loss_hasDerivAt z _).deriv
  have df : Differentiable ℝ loss := fun z => (logit_loss_hasDerivAt z _).differentiableAt
  have hc : Continuous loss := df.continuous
  rcases lt_or_gt_of_ne different with lt | gt
  · have ha : StrictAntiOn loss (Set.Iic targetMargin) := by
      apply strictAntiOn_of_deriv_neg (convex_Iic _) hc.continuousOn
      intro z hz
      rw [interior_Iic, Set.mem_Iio] at hz
      rw [dl]
      exact sub_neg.mpr (Real.sigmoid_lt hz)
    exact ha (Set.mem_Iic.mpr lt.le) (Set.mem_Iic.mpr le_rfl) lt
  · have hm : StrictMonoOn loss (Set.Ici targetMargin) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn
      intro z hz
      rw [interior_Ici, Set.mem_Ioi] at hz
      rw [dl]
      exact sub_pos.mpr (Real.sigmoid_lt hz)
    exact hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr gt.le) gt

variable {X : Type*} [Fintype X]

/-- The full finite population mixed derivative in Theorem 5.1, with
independent covariate pairs carrying the product of their masses. -/
theorem mixed_population_derivative_zero (mass : X → ℝ) (kappa : ℝ)
    (truth direction : X → Nuisance) (g step : X → ℝ)
    (lo : ∀ x, 0 < (truth x).propensity) (hi : ∀ x, (truth x).propensity < 1) :
    HasDerivAt (fun s => deriv (fun u => ∑ x, ∑ y, (mass x * mass y) *
      logitLoss (g x - g y + u * (step x - step y))
        (pairMeanAlong kappa (truth x) (truth y) (direction x) (direction y) s)) 0) 0 0 := by
  let pair (s u : ℝ) (x y : X) := logitLoss (g x - g y + u * (step x - step y))
    (pairMeanAlong kappa (truth x) (truth y) (direction x) (direction y) s)
  let slope (s : ℝ) (x y : X) := deriv (fun u => pair s u x y) 0
  have gradient (s : ℝ) :
      deriv (fun u => ∑ x, ∑ y, (mass x * mass y) * pair s u x y) 0 =
        ∑ x, ∑ y, (mass x * mass y) * slope s x y := by
    have hp (x y : X) : HasDerivAt (fun u => pair s u x y) (slope s x y) 0 :=
      (logit_direction_hasDerivAt (g x - g y) (step x - step y)
        (pairMeanAlong kappa (truth x) (truth y) (direction x) (direction y) s)).differentiableAt.hasDerivAt
    exact (HasDerivAt.fun_sum (fun x _ => HasDerivAt.fun_sum
      (fun y _ => (hp x y).const_mul (mass x * mass y)))).deriv
  change HasDerivAt (fun s => deriv (fun u => ∑ x, ∑ y, (mass x * mass y) * pair s u x y) 0) 0 0
  simp only [gradient]
  have hp (x y : X) : HasDerivAt (fun s => slope s x y) 0 0 :=
    mixed_pair_derivative_zero kappa (g x - g y) (step x - step y)
      (truth x) (truth y) (direction x) (direction y) (lo x) (hi x) (lo y) (hi y)
  simpa only [mul_zero, Finset.sum_const_zero] using
    (HasDerivAt.fun_sum (fun x _ => HasDerivAt.fun_sum
      (fun y _ => (hp x y).const_mul (mass x * mass y))) :
      HasDerivAt (fun s => ∑ x, ∑ y, (mass x * mass y) * slope s x y)
        (∑ x, ∑ y, (mass x * mass y) * 0) 0)

/-- True-nuisance population risk after averaging the raw labels
conditional on a pair of covariates. The weights are positive on support. -/
def populationLoss (mass : X → ℝ) (kappa : ℝ) (tau g : X → ℝ) : ℝ :=
  ∑ x, ∑ y, (mass x * mass y) *
    logitLoss (g x - g y) (Real.sigmoid ((tau x - tau y) / kappa))

/-- Theorem 5.2. Strict pairwise optimality across the positive-mass support
identifies the scaled treatment effect up to a common additive constant. -/
theorem population_minimizers [Nonempty X] (mass : X → ℝ) (positive : ∀ x, 0 < mass x)
    (kappa : ℝ) (tau g : X → ℝ) :
    (∀ other, populationLoss mass kappa tau g ≤ populationLoss mass kappa tau other) ↔
      ∃ c : ℝ, ∀ x, g x = tau x / kappa + c := by
  classical
  let oracle := fun x => tau x / kappa
  let term := fun (score : X → ℝ) (x y : X) => (mass x * mass y) *
    logitLoss (score x - score y) (Real.sigmoid ((tau x - tau y) / kappa))
  have termStrict (score : X → ℝ) (x y : X) (ne : score x - score y ≠ oracle x - oracle y) :
      term oracle x y < term score x y := by
    have h := logit_loss_strict_at_target (oracle x - oracle y) (score x - score y) ne
    rw [show oracle x - oracle y = (tau x - tau y) / kappa by exact (sub_div ..).symm] at h
    dsimp [term]
    rw [show oracle x - oracle y = (tau x - tau y) / kappa by exact (sub_div ..).symm]
    exact mul_lt_mul_of_pos_left h (mul_pos (positive x) (positive y))
  have termLe (score : X → ℝ) (x y : X) : term oracle x y ≤ term score x y := by
    by_cases eq : score x - score y = oracle x - oracle y
    · simp [term, eq]
    · exact (termStrict score x y eq).le
  constructor
  · intro minimal
    have margins (x y : X) : g x - g y = oracle x - oracle y := by
      by_contra ne
      have inner : (∑ v, term oracle x v) < ∑ v, term g x v :=
        Finset.sum_lt_sum (fun v _ => termLe g x v) ⟨y, Finset.mem_univ y, termStrict g x y ne⟩
      have outer : (∑ u, ∑ v, term oracle u v) < ∑ u, ∑ v, term g u v :=
        Finset.sum_lt_sum (fun u _ => Finset.sum_le_sum (fun v _ => termLe g u v))
          ⟨x, Finset.mem_univ x, inner⟩
      exact not_lt_of_ge (minimal oracle) outer
    let x0 := Classical.choice (inferInstance : Nonempty X)
    refine ⟨g x0 - oracle x0, fun x => ?_⟩
    have h := margins x x0
    change g x = oracle x + (g x0 - oracle x0)
    linarith
  · rintro ⟨c, shift⟩ other
    change (∑ x, ∑ y, term g x y) ≤ ∑ x, ∑ y, term other x y
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    have eq : g x - g y = oracle x - oracle y := by
      rw [shift x, shift y]
      simp [oracle]
    have same : term g x y = term oracle x y := by simp [term, eq]
    rw [same]
    exact termLe other x y

theorem scaled_score_preserves_order (kappa a b c : ℝ) (positive : 0 < kappa) (h : a < b) :
    a / kappa + c < b / kappa + c :=
  by linarith [(div_lt_div_iff_of_pos_right positive).2 h]

/-- The soft label in the clipping example with kappa = 1/2. The nuisance
path adds s to the treatment response in the higher-effect stratum. -/
def clippingSoft (targetMargin s : ℝ) : ℝ :=
  Real.sigmoid (targetMargin + 2 * s)

def clippingTreatedLabel (targetMargin s error : ℝ) : ℝ :=
  let soft := clippingSoft targetMargin s
  soft + 2 * soft * (1 - soft) * (2 * (error - s))

def clipProbability (label : ℝ) : ℝ :=
  max 0 (min 1 label)

/-- One half of the mass is control with no residual, and the treated masses
are 2/5 and 1/10 with errors -1 and 4 respectively. -/
def clippedMeanAlong (targetMargin s : ℝ) : ℝ :=
  (1 / 2) * clippingSoft targetMargin s +
    (2 / 5) * clipProbability (clippingTreatedLabel targetMargin s (-1)) +
      (1 / 10) * clipProbability (clippingTreatedLabel targetMargin s 4)

theorem clipping_margin_exists : ∃ z : ℝ, 0 < z ∧ Real.sigmoid z = 3 / 5 := by
  have h : (3 / 5 : ℝ) ∈ Set.range Real.sigmoid := by
    rw [Real.range_sigmoid]
    exact ⟨by norm_num, by norm_num⟩
  obtain ⟨z, hz⟩ := h
  have hgt : Real.sigmoid 0 < Real.sigmoid z := by rw [Real.sigmoid_zero, hz]; norm_num
  exact ⟨z, Real.sigmoid_lt_iff.mp hgt, hz⟩

theorem clipped_mean_at_truth (z : ℝ) (soft : Real.sigmoid z = 3 / 5) :
    clippedMeanAlong z 0 = 2 / 5 := by
  norm_num [clippedMeanAlong, clipProbability, clippingTreatedLabel, clippingSoft, soft, min_def, max_def]

/-- The clipped objective can have a nonzero nuisance derivative at the truth.
The two treated labels are strictly beyond the clipping thresholds there. -/
theorem clipped_mean_hasDerivAt (z : ℝ) (soft : Real.sigmoid z = 3 / 5) :
    HasDerivAt (clippedMeanAlong z) (6 / 25) 0 := by
  have inner : HasDerivAt (fun s : ℝ => z + 2 * s) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add z
  have hsig := (Real.hasDerivAt_sigmoid (z + 2 * 0)).comp
    (h := fun s : ℝ => z + 2 * s) 0 inner
  have hs : HasDerivAt (clippingSoft z) (12 / 25) 0 := by
    convert hsig using 1
    · rfl
    · norm_num [soft]
  let low := fun s => clippingTreatedLabel z s (-1)
  let high := fun s => clippingTreatedLabel z s 4
  have lowCont : ContinuousAt low 0 := by unfold low clippingTreatedLabel clippingSoft; fun_prop
  have highCont : ContinuousAt high 0 := by unfold high clippingTreatedLabel clippingSoft; fun_prop
  have low0 : low 0 < 0 := by norm_num [low, clippingTreatedLabel, clippingSoft, soft]
  have high0 : 1 < high 0 := by norm_num [high, clippingTreatedLabel, clippingSoft, soft]
  have lowNear : ∀ᶠ s in 𝓝 0, low s < 0 := lowCont.eventually (gt_mem_nhds low0)
  have highNear : ∀ᶠ s in 𝓝 0, 1 < high s := highCont.eventually (lt_mem_nhds high0)
  have eq : clippedMeanAlong z =ᶠ[𝓝 0] (fun s => (1 / 2) * clippingSoft z s + 1 / 10) := by
    filter_upwards [lowNear, highNear] with s hlo hhi
    change (1 / 2) * clippingSoft z s + (2 / 5) * clipProbability (low s) +
      (1 / 10) * clipProbability (high s) = _
    have lowOne : low s ≤ 1 := by linarith
    simp [clipProbability, min_eq_right lowOne, max_eq_left hlo.le, min_eq_left hhi.le]
  have hp := ((hs.const_mul (1 / 2)).add_const (1 / 10)).congr_of_eventuallyEq eq
  convert hp using 1
  norm_num

theorem clipped_mixed_derivative_nonzero (z margin : ℝ) (soft : Real.sigmoid z = 3 / 5) :
    HasDerivAt (fun s => deriv (fun u => logitLoss (margin + u * 1) (clippedMeanAlong z s)) 0)
      (-(6 / 25)) 0 := by
  have eq : (fun s => deriv (fun u => logitLoss (margin + u * 1) (clippedMeanAlong z s)) 0) =
      (fun _ => Real.sigmoid margin) - clippedMeanAlong z := by
    funext s
    exact (logit_direction_derivative margin 1 _).trans (mul_one _)
  rw [eq]
  simpa only [zero_sub] using
    (hasDerivAt_const (0 : ℝ) (Real.sigmoid margin)).sub (clipped_mean_hasDerivAt z soft)

end

end OpenCausalScienceAnalysis.Estimation.RankLearner
