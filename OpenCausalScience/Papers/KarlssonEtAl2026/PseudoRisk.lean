module
public import OpenCausalScience.Probability.ConditionalIndependence
public import OpenCausalScience.Probability.FiniteSummation

/-! Karlsson, De Bartolomeis, Dahabreh and Krijthe (AISTATS 2026),
Eq. (3), Theorem 1 and §4.2. Finite rational trial laws with fixed nuisance
functions and known Bernoulli assignment probabilities. -/

namespace OpenCausalScience.Papers.KarlssonEtAl2026.PseudoRisk

@[expose] public section

open OpenCausalScience.Probability FiniteSummation

variable {Ω : Type}

def expectation (law : FiniteLaw Ω) (f : Ω → Rat) : Rat :=
  sumOver law.atoms (fun u => law.weight u * f u)

def variance (law : FiniteLaw Ω) (f : Ω → Rat) : Rat :=
  expectation law (fun u => (f u - expectation law f) ^ 2)

theorem expectation_add (law : FiniteLaw Ω) (f g : Ω → Rat) :
    expectation law (fun u => f u + g u) = expectation law f + expectation law g := by
  unfold expectation
  induction law.atoms with
  | nil => simp [sumOver, Rat.zero_add]
  | cons u tail ih =>
    simp only [sumOver, List.map_cons, List.sum_cons] at ih ⊢
    rw [Rat.mul_add, ih]
    grind

theorem expectation_scale (law : FiniteLaw Ω) (c : Rat) (f : Ω → Rat) :
    expectation law (fun u => c * f u) = c * expectation law f := by
  unfold expectation
  rw [← sum_mul_left]
  exact sum_congr _ _ _ (fun _ _ => by grind)

theorem expectation_mono (law : FiniteLaw Ω) (f g : Ω → Rat)
    (ordered : ∀ u ∈ law.atoms, f u ≤ g u) :
    expectation law f ≤ expectation law g := by
  have nonnegative := law.nonnegative
  unfold expectation
  generalize atomsEq : law.atoms = atoms at nonnegative ordered ⊢
  clear atomsEq
  induction atoms with
  | nil => simp [sumOver]
  | cons u tail ih =>
    simp only [sumOver, List.map_cons, List.sum_cons] at ih ⊢
    have head := Rat.mul_le_mul_of_nonneg_left
      (ordered u List.mem_cons_self) (nonnegative u List.mem_cons_self)
    have rest := ih
      (fun v hv => nonnegative v (List.mem_cons_of_mem _ hv))
      (fun v hv => ordered v (List.mem_cons_of_mem _ hv))
    grind

theorem sq_nonnegative (x : Rat) : 0 ≤ x ^ 2 := by
  by_cases hx : 0 ≤ x
  · have h := Rat.mul_nonneg hx hx
    grind
  · have hneg : 0 ≤ -x := by grind
    have h := Rat.mul_nonneg hneg hneg
    grind

private theorem sq_add_le (x y : Rat) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  have h := sq_nonnegative (x - y)
  grind

/-- The sample identity in §4.2 and Appendix A.2 with its corrected sign. -/
theorem squared_loss_decomposition (psi cate f : Rat) :
    (psi - f) ^ 2 = (cate - f) ^ 2 + 2 * (cate - f) * (psi - cate) + (psi - cate) ^ 2 := by
  grind

theorem printed_cross_term_fails :
    ((2 : Rat) - 0) ^ 2 ≠ (1 - 0) ^ 2 - 2 * (1 - 0) * (2 - 1) + (2 - 1) ^ 2 := by
  decide +kernel

/-- Eq. (3) evaluated at the arm's observed potential outcome. -/
def pseudoOutcome (p y0 y1 h0 h1 : Rat) (treated : Bool) : Rat :=
  if treated then (y1 - h1) / p + h1 - h0
  else -(y0 - h0) / (1 - p) + h1 - h0

def assignmentMean (p control treated : Rat) : Rat :=
  (1 - p) * control + p * treated

/-- For randomized assignment, the score averages to the individual effect.
Averaging over units with the same covariates gives the CATE. -/
theorem assignment_mean_pseudo_outcome (p y0 y1 h0 h1 : Rat)
    (lo : 0 < p) (hi : p < 1) :
    assignmentMean p (pseudoOutcome p y0 y1 h0 h1 false) (pseudoOutcome p y0 y1 h0 h1 true)
      = y1 - y0 := by
  have qne : 1 - p ≠ 0 := by grind
  have h1cancel := Rat.div_mul_cancel (a := y1 - h1) (Rat.ne_of_gt lo)
  have h0cancel := Rat.div_mul_cancel (a := -(y0 - h0)) qne
  simp only [assignmentMean, pseudoOutcome, Bool.false_eq_true, ↓reduceIte]
  grind

/-- In a 1:1 trial the R-loss with the arm-average nuisance is one quarter
of the squared pseudo-loss for every observation and candidate. -/
theorem balanced_r_loss (y0 y1 h0 h1 f : Rat) (treated : Bool) :
    ((if treated then y1 else y0) - (h0 + h1) / 2 -
      ((if treated then 1 else 0) - 1 / 2) * f) ^ 2 =
      (pseudoOutcome (1 / 2) y0 y1 h0 h1 treated - f) ^ 2 / 4 := by
  cases treated <;> simp [pseudoOutcome, Rat.div_def] <;> grind

def trialExpectation (law : FiniteLaw Ω) (p : Ω → Rat) (f : Ω → Bool → Rat) : Rat :=
  expectation law (fun u => assignmentMean (p u) (f u false) (f u true))

def trialVariance (law : FiniteLaw Ω) (p : Ω → Rat) (f : Ω → Bool → Rat) : Rat :=
  trialExpectation law p (fun u a => (f u a - trialExpectation law p f) ^ 2)

def crossTerm (p y0 y1 h0 h1 cate f : Rat) (a : Bool) : Rat :=
  (cate - f) * (pseudoOutcome p y0 y1 h0 h1 a - cate)

theorem cross_term_mean_zero (law : FiniteLaw Ω) (p y0 y1 h0 h1 cate f : Ω → Rat)
    (overlap : ∀ u ∈ law.atoms, 0 < p u ∧ p u < 1)
    (center : expectation law (fun u => (cate u - f u) * (y1 u - y0 u - cate u)) = 0) :
    trialExpectation law p (fun u => crossTerm (p u) (y0 u) (y1 u) (h0 u) (h1 u) (cate u) (f u)) =
      0 := by
  rw [← center]
  unfold trialExpectation expectation
  apply sum_congr
  intro u hu
  have mean := assignment_mean_pseudo_outcome (p u) (y0 u) (y1 u) (h0 u) (h1 u)
    (overlap u hu).1 (overlap u hu).2
  unfold assignmentMean at mean ⊢
  unfold crossTerm
  grind

/-- Population pseudo-risk differs from true risk by a term independent of the
candidate. The centering hypothesis follows by conditioning on covariates,
where the candidate is fixed and the CATE is the mean potential difference. -/
theorem population_pseudo_risk (law : FiniteLaw Ω) (p y0 y1 h0 h1 cate f : Ω → Rat)
    (overlap : ∀ u ∈ law.atoms, 0 < p u ∧ p u < 1)
    (center : expectation law (fun u => (cate u - f u) * (y1 u - y0 u - cate u)) = 0) :
    trialExpectation law p (fun u a => (pseudoOutcome (p u) (y0 u) (y1 u) (h0 u) (h1 u) a - f u) ^ 2) =
      expectation law (fun u => (cate u - f u) ^ 2) +
        trialExpectation law p
          (fun u a => (pseudoOutcome (p u) (y0 u) (y1 u) (h0 u) (h1 u) a - cate u) ^ 2) := by
  unfold trialExpectation
  calc
    _ = expectation law (fun u =>
        ((cate u - f u) ^ 2 + 2 * ((cate u - f u) * (y1 u - y0 u - cate u))) +
          assignmentMean (p u)
            ((pseudoOutcome (p u) (y0 u) (y1 u) (h0 u) (h1 u) false - cate u) ^ 2)
            ((pseudoOutcome (p u) (y0 u) (y1 u) (h0 u) (h1 u) true - cate u) ^ 2)) := by
      unfold expectation
      apply sum_congr
      intro u hu
      have h := assignment_mean_pseudo_outcome (p u) (y0 u) (y1 u) (h0 u) (h1 u)
        (overlap u hu).1 (overlap u hu).2
      unfold assignmentMean at h ⊢
      grind
    _ = _ := by rw [expectation_add, expectation_add, expectation_scale, center]; grind

/-- The population identity within any covariate stratum. The candidate,
propensity and fixed nuisances are constant on that stratum. -/
theorem stratum_pseudo_risk (law : FiniteLaw Ω) (normalized : expectation law (fun _ => 1) = 1)
    (y0 y1 : Ω → Rat) (p h0 h1 f : Rat) (lo : 0 < p) (hi : p < 1) :
    let cate := expectation law (fun u => y1 u - y0 u)
    trialExpectation law (fun _ => p) (fun u a => (pseudoOutcome p (y0 u) (y1 u) h0 h1 a - f) ^ 2) =
      (cate - f) ^ 2 +
        trialExpectation law (fun _ => p) (fun u a => (pseudoOutcome p (y0 u) (y1 u) h0 h1 a - cate) ^ 2) := by
  let cate := expectation law (fun u => y1 u - y0 u)
  have const (d : Rat) : expectation law (fun _ => d) = d := by
    simpa only [Rat.mul_one, normalized] using expectation_scale law d (fun _ => 1)
  have center : expectation law (fun u => (cate - f) * (y1 u - y0 u - cate)) = 0 := by
    rw [expectation_scale]
    have residual : expectation law (fun u => y1 u - y0 u - cate) = 0 := by
      have eq : (fun u => y1 u - y0 u - cate) = (fun u => (y1 u - y0 u) + -cate) := by
        funext u
        grind
      rw [eq, expectation_add, const]
      change cate + -cate = 0
      grind
    rw [residual, Rat.mul_zero]
  simpa only [const] using population_pseudo_risk law (fun _ => p) y0 y1 (fun _ => h0)
    (fun _ => h1) (fun _ => cate) (fun _ => f) (fun _ _ => ⟨lo, hi⟩) center

/-- The two-arm score moment about the individual effect. -/
theorem assignment_squared_error (p y0 y1 h0 h1 : Rat) (lo : 0 < p) (hi : p < 1) :
    assignmentMean p ((pseudoOutcome p y0 y1 h0 h1 false - (y1 - y0)) ^ 2)
      ((pseudoOutcome p y0 y1 h0 h1 true - (y1 - y0)) ^ 2) =
      p * (1 - p) * ((y0 - h0) / (1 - p) + (y1 - h1) / p) ^ 2 := by
  have h0cancel := Rat.div_mul_cancel (a := y0 - h0) (show 1 - p ≠ 0 by grind)
  have h1cancel := Rat.div_mul_cancel (a := y1 - h1) (Rat.ne_of_gt lo)
  have negDiv : -(y0 - h0) / (1 - p) = -((y0 - h0) / (1 - p)) := by
    simp [Rat.div_def, Rat.neg_mul]
  simp only [assignmentMean, pseudoOutcome, Bool.false_eq_true, ↓reduceIte, negDiv]
  grind

private theorem assignment_squared_error_le (p y0 y1 h0 h1 : Rat) (lo : 0 < p) (hi : p < 1) :
    assignmentMean p ((pseudoOutcome p y0 y1 h0 h1 false - (y1 - y0)) ^ 2)
      ((pseudoOutcome p y0 y1 h0 h1 true - (y1 - y0)) ^ 2) ≤
      2 * ((1 - p) / p * (y1 - h1) ^ 2 + p / (1 - p) * (y0 - h0) ^ 2) := by
  rw [assignment_squared_error p y0 y1 h0 h1 lo hi]
  let u := (y0 - h0) / (1 - p)
  let v := (y1 - h1) / p
  have qne : 1 - p ≠ 0 := by grind
  have hu : u * (1 - p) = y0 - h0 := Rat.div_mul_cancel qne
  have hv : v * p = y1 - h1 := Rat.div_mul_cancel (Rat.ne_of_gt lo)
  have h0weight := Rat.div_mul_cancel (a := p) qne
  have h1weight := Rat.div_mul_cancel (a := 1 - p) (Rat.ne_of_gt lo)
  have h0 : p * (1 - p) * u ^ 2 = p / (1 - p) * (y0 - h0) ^ 2 := by
    rw [← hu]
    grind
  have h1 : p * (1 - p) * v ^ 2 = (1 - p) / p * (y1 - h1) ^ 2 := by
    rw [← hv]
    grind
  have nonneg : 0 ≤ p * (1 - p) := Rat.mul_nonneg (by grind) (by grind)
  calc
    _ ≤ p * (1 - p) * (2 * (u ^ 2 + v ^ 2)) :=
      Rat.mul_le_mul_of_nonneg_left (sq_add_le u v) nonneg
    _ = _ := by grind

/-- Second-moment bound with the two squared residuals averaged over the trial
population, as in the potential-outcome expression in Appendix A.3. -/
theorem standardized_cross_term_bound (law : FiniteLaw Ω) (p y0 y1 h0 h1 cate f : Ω → Rat)
    (C : Rat) (overlap : ∀ u ∈ law.atoms, 0 < p u ∧ p u < 1)
    (bounded : ∀ u ∈ law.atoms, (cate u - f u) ^ 2 ≤ C) :
    trialExpectation law p
      (fun u a => (crossTerm (p u) (y0 u) (y1 u) (h0 u) (h1 u) (cate u) (f u) a) ^ 2) ≤
      C * expectation law (fun u =>
        2 * ((1 - p u) / p u * (y1 u - h1 u) ^ 2 + p u / (1 - p u) * (y0 u - h0 u) ^ 2) +
          (y1 u - y0 u - cate u) ^ 2) := by
  unfold trialExpectation
  rw [← expectation_scale]
  apply expectation_mono
  intro u hu
  let e := p u
  let score := pseudoOutcome e (y0 u) (y1 u) (h0 u) (h1 u)
  let effect := y1 u - y0 u
  let c := cate u
  let d := c - f u
  have lo : 0 < e := (overlap u hu).1
  have hi : e < 1 := (overlap u hu).2
  let moment := assignmentMean e ((score false - c) ^ 2) ((score true - c) ^ 2)
  have nonnegative : 0 ≤ moment := by
    have hc := Rat.mul_nonneg (a := 1 - e) (by grind) (sq_nonnegative (score false - c))
    have ht := Rat.mul_nonneg (a := e) (by grind) (sq_nonnegative (score true - c))
    unfold moment assignmentMean
    exact Rat.add_nonneg hc ht
  have mean : assignmentMean e (score false) (score true) = effect :=
    assignment_mean_pseudo_outcome e _ _ _ _ lo hi
  have center : moment = (effect - c) ^ 2 +
      assignmentMean e ((score false - effect) ^ 2) ((score true - effect) ^ 2) := by
    unfold moment assignmentMean at *
    grind
  have hbound := assignment_squared_error_le e (y0 u) (y1 u) (h0 u) (h1 u) lo hi
  change assignmentMean e ((d * (score false - c)) ^ 2) ((d * (score true - c)) ^ 2) ≤ _
  have scale : assignmentMean e ((d * (score false - c)) ^ 2) ((d * (score true - c)) ^ 2) =
      d ^ 2 * moment := by
    unfold moment assignmentMean
    grind
  rw [scale]
  have order := Rat.mul_le_mul_of_nonneg_right (bounded u hu) nonnegative
  have Cnonneg : 0 ≤ C := Rat.le_trans (sq_nonnegative d) (bounded u hu)
  apply Rat.le_trans order
  apply Rat.mul_le_mul_of_nonneg_left _ Cnonneg
  change moment ≤ 2 * ((1 - e) / e * (y1 u - h1 u) ^ 2 + e / (1 - e) * (y0 u - h0 u) ^ 2) +
    (effect - c) ^ 2
  rw [center]
  change assignmentMean e ((score false - effect) ^ 2) ((score true - effect) ^ 2) ≤ _ at hbound
  grind

/-- The variance bound for a fixed candidate, with risks standardized to the
trial covariate distribution. -/
theorem standardized_variance_bound (law : FiniteLaw Ω) (p y0 y1 h0 h1 cate f : Ω → Rat)
    (C : Rat) (overlap : ∀ u ∈ law.atoms, 0 < p u ∧ p u < 1)
    (bounded : ∀ u ∈ law.atoms, (cate u - f u) ^ 2 ≤ C)
    (center : expectation law (fun u => (cate u - f u) * (y1 u - y0 u - cate u)) = 0) :
    trialVariance law p (fun u => crossTerm (p u) (y0 u) (y1 u) (h0 u) (h1 u) (cate u) (f u)) ≤
      C * expectation law (fun u =>
        2 * ((1 - p u) / p u * (y1 u - h1 u) ^ 2 + p u / (1 - p u) * (y0 u - h0 u) ^ 2) +
          (y1 u - y0 u - cate u) ^ 2) := by
  rw [trialVariance, cross_term_mean_zero law p y0 y1 h0 h1 cate f overlap center]
  simpa [Rat.sub_eq_add_neg, Rat.add_zero] using
    standardized_cross_term_bound law p y0 y1 h0 h1 cate f C overlap bounded

end

end OpenCausalScience.Papers.KarlssonEtAl2026.PseudoRisk
