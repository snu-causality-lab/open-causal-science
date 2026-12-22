import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointParityMoments
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointFiniteScore
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! The precision gap is the variance of the actual finite adjustment score. -/

namespace NPAdjustment.JointParity

open scoped Classical BigOperators
open NPAdjustment.JointFiniteProxy

variable {Action : Type*} [Fintype Action] [DecidableEq Action] {n : Nat}

noncomputable def experimentMass (p : Action → ℝ) (u : Action × Bits n) : ℝ :=
  p u.1 * uniformWeight n u.2

theorem uniformWeight_product (b : Bits n) :
    uniformWeight n b = ∏ _ : Fin (n + 1), (2 : ℝ)⁻¹ := by
  simp [uniformWeight, Bits, Nat.cast_pow]

noncomputable def observedMass {Stratum : Type*} [DecidableEq Stratum]
    (observe : Bits n → Stratum) (s : Stratum) : ℝ :=
  ∑ b, if observe b = s then uniformWeight n b else 0

private theorem uniformWeight_positive (b : Bits n) : 0 < uniformWeight n b := by
  unfold uniformWeight
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

private theorem observedMass_positive {Stratum : Type*} [DecidableEq Stratum]
    (observe : Bits n → Stratum) (b : Bits n) : 0 < observedMass observe (observe b) := by
  apply Finset.sum_pos'
  · intro v _
    split <;> simp [uniformWeight_positive v |>.le]
  · exact ⟨b, Finset.mem_univ b, by simp [uniformWeight_positive b]⟩

private theorem experiment_cell_sum {Stratum : Type*} [DecidableEq Stratum]
    (p : Action → ℝ) (observe : Bits n → Stratum) (q : Bits n → ℝ)
    (a : Action) (s : Stratum) :
    (∑ u : Action × Bits n, if u.1 = a ∧ observe u.2 = s then p u.1 * q u.2 else 0) =
      p a * ∑ b, if observe b = s then q b else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : observe b = s <;> simp [h]
  · intro a' _ inequality
    simp [inequality]
  · simp

private theorem experiment_cellMass {Stratum : Type*} [DecidableEq Stratum]
    (p : Action → ℝ) (observe : Bits n → Stratum) (a : Action) (s : Stratum) :
    cellMass (experimentMass (n := n) p) Prod.fst (observe ∘ Prod.snd) a s =
      p a * observedMass observe s := by
  exact experiment_cell_sum p observe (uniformWeight n) a s

omit [DecidableEq Action] in
private theorem experiment_expectation (p : Action → ℝ) (a : Action → ℝ)
    (b : Bits n → ℝ) :
    (∑ u : Action × Bits n, experimentMass (n := n) p u * (a u.1 * b u.2)) =
      (∑ x, p x * a x) * average (uniformWeight n) b := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  unfold average
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  dsimp [experimentMass]
  ring

omit [DecidableEq Action] in
private theorem experiment_marginal {Stratum : Type*} [DecidableEq Stratum]
    (p : Action → ℝ) (normalize : ∑ a, p a = 1) (observe : Bits n → Stratum) (s : Stratum) :
    (∑ u : Action × Bits n, if observe u.2 = s then experimentMass (n := n) p u else 0) =
      observedMass observe s := by
  calc
    _ = ∑ u : Action × Bits n, experimentMass (n := n) p u *
        ((fun _ : Action => (1 : ℝ)) u.1 * (if observe u.2 = s then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : observe u.2 = s <;> simp [h]
    _ = _ := by
      rw [experiment_expectation p (fun _ => 1) (fun b => if observe b = s then 1 else 0)]
      simp only [mul_one, normalize, one_mul, average, observedMass]
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : observe b = s <;> simp [h]

private theorem experiment_propensity {Stratum : Type*} [DecidableEq Stratum]
    (p : Action → ℝ) (normalize : ∑ a, p a = 1)
    (observe : Bits n → Stratum) (a : Action) (b : Bits n) :
    propensity (experimentMass (n := n) p) Prod.fst (observe ∘ Prod.snd) a (observe b) = p a := by
  unfold propensity
  rw [experiment_cellMass, show (∑ u : Action × Bits n,
    if (observe ∘ Prod.snd) u = observe b then experimentMass (n := n) p u else 0) =
      observedMass observe (observe b) from experiment_marginal p normalize observe (observe b)]
  exact mul_div_cancel_right₀ _ (ne_of_gt (observedMass_positive observe b))

private theorem experiment_regression {Stratum : Type*} [DecidableEq Stratum]
    (p : Action → ℝ) (positive : ∀ a, 0 < p a)
    (observe : Bits n → Stratum) (a : Action) (b : Bits n) :
    regression (experimentMass (n := n) p) Prod.fst (observe ∘ Prod.snd)
        (outcome ∘ Prod.snd) a (observe b) =
      (∑ z, if observe z = observe b then uniformWeight n z * outcome z else 0) /
        observedMass observe (observe b) := by
  unfold regression
  rw [experiment_cellMass]
  have h : (∑ u : Action × Bits n,
      if u.1 = a ∧ observe u.2 = observe b then experimentMass (n := n) p u * outcome u.2 else 0) =
      p a * ∑ z, if observe z = observe b then uniformWeight n z * outcome z else 0 := by
    simpa only [experimentMass, mul_assoc] using experiment_cell_sum p observe
      (fun z => uniformWeight n z * outcome z) a (observe b)
  rw [show (∑ u : Action × Bits n, if Prod.fst u = a ∧ (observe ∘ Prod.snd) u = observe b
    then experimentMass (n := n) p u * (outcome ∘ Prod.snd) u else 0) = _ from h]
  exact mul_div_mul_left _ _ (ne_of_gt (positive a))

private theorem experiment_coarse_regression {Coarse : Type*} [DecidableEq Coarse]
    (p : Action → ℝ) (positive : ∀ a, 0 < p a)
    (j : Fin (n + 1)) (S : Fin (n + 1) → Prop) (hj : ¬ S j)
    (observe : Bits n → Coarse)
    (restricted : ∀ a b, (∀ i, S i → a i = b i) → observe a = observe b)
    (a : Action) (b : Bits n) :
    regression (experimentMass (n := n) p) Prod.fst ((observe ∘ reports) ∘ Prod.snd)
      (outcome ∘ Prod.snd) a (observe (reports b)) = 0 := by
  have h := experiment_regression p positive (observe ∘ reports) a b
  simp only [Function.comp_apply] at h
  rw [h]
  rw [omitted_report_moment_zero j S hj observe restricted, zero_div]

private theorem experiment_fine_regression (p : Action → ℝ) (positive : ∀ a, 0 < p a)
    (a : Action) (b : Bits n) :
    regression (experimentMass (n := n) p) Prod.fst (reports ∘ Prod.snd)
      (outcome ∘ Prod.snd) a (reports b) = outcome b := by
  classical
  rw [experiment_regression p positive reports]
  have equal (z : Bits n) : reports z = reports b ↔ z = b := (reportEquiv n).injective.eq_iff
  simp only [equal, observedMass, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact mul_div_cancel_left₀ _ (ne_of_gt (uniformWeight_positive b))

omit [DecidableEq Action] in
private theorem experiment_outcome_mean (p : Action → ℝ) :
    (∑ u : Action × Bits n, experimentMass (n := n) p u * outcome u.2) = 0 := by
  simpa only [one_mul, outcome_mean, mul_zero] using
    experiment_expectation p (fun _ => 1) (@outcome n)

private theorem fine_score (p : Action → ℝ) (positive : ∀ a, 0 < p a)
    (coeff : Action → ℝ) (u : Action × Bits n) :
    adjustmentScore (experimentMass (n := n) p) Prod.fst (reports ∘ Prod.snd) coeff
        (outcome ∘ Prod.snd) u =
      (∑ a, coeff a) * outcome u.2 := by
  have center (a : Action) : meanFromRegression (experimentMass (n := n) p) Prod.fst
      (reports ∘ Prod.snd) (outcome ∘ Prod.snd) a = 0 := by
    unfold meanFromRegression
    simpa only [Function.comp_apply, experiment_fine_regression p positive] using
      experiment_outcome_mean (n := n) p
  simp [adjustmentScore, experiment_fine_regression p positive, center, Finset.sum_mul]

private theorem coarse_score {Coarse : Type*} [DecidableEq Coarse]
    (p : Action → ℝ) (positive : ∀ a, 0 < p a) (normalize : ∑ a, p a = 1)
    (j : Fin (n + 1)) (S : Fin (n + 1) → Prop) (hj : ¬ S j)
    (observe : Bits n → Coarse)
    (restricted : ∀ a b, (∀ i, S i → a i = b i) → observe a = observe b)
    (coeff : Action → ℝ) (u : Action × Bits n) :
    adjustmentScore (experimentMass (n := n) p) Prod.fst ((observe ∘ reports) ∘ Prod.snd)
        coeff (outcome ∘ Prod.snd) u =
      (coeff u.1 / p u.1) * outcome u.2 := by
  classical
  have reg := experiment_coarse_regression p positive j S hj observe restricted
  have center (a : Action) : meanFromRegression (experimentMass (n := n) p) Prod.fst
      ((observe ∘ reports) ∘ Prod.snd) (outcome ∘ Prod.snd) a = 0 := by
    simp [meanFromRegression, reg]
  have prop := experiment_propensity p normalize (observe ∘ reports)
  unfold adjustmentScore
  calc
    _ = ∑ a, if u.1 = a then coeff a * (outcome u.2 / p a) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      change coeff a * ((if u.1 = a then (outcome u.2 - _) /
        propensity (experimentMass (n := n) p) Prod.fst ((observe ∘ reports) ∘ Prod.snd) a
          ((observe ∘ reports) u.2) else 0) + _ - _) = _
      simp only [Function.comp_apply]
      rw [reg a u.2, show propensity (experimentMass (n := n) p) Prod.fst
        ((observe ∘ reports) ∘ Prod.snd) a (observe (reports u.2)) = p a from prop a u.2, center a]
      by_cases h : u.1 = a <;> simp [h]
    _ = _ := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring

omit [DecidableEq Action] in
private theorem mean_weighted_outcome (p : Action → ℝ) (a : Action → ℝ) :
    (∑ u : Action × Bits n, experimentMass (n := n) p u * (a u.1 * outcome u.2)) = 0 := by
  rw [experiment_expectation, outcome_mean, mul_zero]

omit [DecidableEq Action] in
private theorem second_weighted_outcome (p : Action → ℝ) (a : Action → ℝ) :
    (∑ u : Action × Bits n, experimentMass (n := n) p u * (a u.1 * outcome u.2) ^ 2) =
      ∑ x, p x * a x ^ 2 := by
  have h := experiment_expectation p (fun t => a t ^ 2) (fun b : Bits n => outcome b ^ 2)
  rw [outcome_second_moment n, mul_one] at h
  simpa only [mul_pow] using h

/-- In the finite law itself, the loss difference is exactly the randomized
contrast penalty. The omitted report remains absent for every member of the
coarse comparison row. -/
theorem finite_variance_gap {Coarse : Type*} [DecidableEq Coarse]
    (p : Action → ℝ) (positive : ∀ a, 0 < p a) (normalize : ∑ a, p a = 1)
    (j : Fin (n + 1)) (S : Fin (n + 1) → Prop) (hj : ¬ S j)
    (observe : Bits n → Coarse)
    (restricted : ∀ a b, (∀ i, S i → a i = b i) → observe a = observe b)
    (coeff : Action → ℝ) :
    adjustmentVariance (experimentMass (n := n) p) Prod.fst ((observe ∘ reports) ∘ Prod.snd)
        coeff (outcome ∘ Prod.snd) -
      adjustmentVariance (experimentMass (n := n) p) Prod.fst (reports ∘ Prod.snd)
        coeff (outcome ∘ Prod.snd) =
      contrastPenalty coeff p := by
  unfold adjustmentVariance
  dsimp only
  simp only [coarse_score p positive normalize j S hj observe restricted,
    fine_score p positive]
  have coarseSecond := second_weighted_outcome (n := n) p (fun a => coeff a / p a)
  have fineSecond := second_weighted_outcome (n := n) p (fun _ => ∑ a, coeff a)
  have coarseMean := mean_weighted_outcome (n := n) p (fun a => coeff a / p a)
  have fineMean := mean_weighted_outcome (n := n) p (fun _ => ∑ a, coeff a)
  rw [coarseSecond, fineSecond, coarseMean, fineMean]
  have coarseTerm (a : Action) : p a * (coeff a / p a) ^ 2 = coeff a ^ 2 / p a := by
    field_simp [(positive a).ne']
  simp only [coarseTerm, zero_pow (by decide : 2 ≠ 0), sub_zero, contrastPenalty]
  rw [← Finset.sum_mul, normalize, one_mul]

variable {Index : Type*} {Level : Index → Type*}
variable [Fintype Index] [DecidableEq Index] [∀ i, Fintype (Level i)]

theorem finite_strict_product_variance {Coarse : Type*} [DecidableEq Coarse]
    (k : Index) (x y : Level k) (different : x ≠ y)
    (j : Fin (n + 1)) (S : Fin (n + 1) → Prop) (hj : ¬ S j)
    (observe : Bits n → Coarse)
    (restricted : ∀ a b, (∀ i, S i → a i = b i) → observe a = observe b)
    (coeff : (∀ i, Level i) → ℝ) (nonzero : ∃ a, coeff a ≠ 0) :
    ∃ p : ∀ i, Level i → ℝ, (∀ i z, 0 < p i z) ∧ (∀ i, ∑ z, p i z = 1) ∧
      let mass := experimentMass (n := n) (JointWitness.jointMass p)
      adjustmentVariance mass Prod.fst (reports ∘ Prod.snd) coeff (outcome ∘ Prod.snd) <
        adjustmentVariance mass Prod.fst ((observe ∘ reports) ∘ Prod.snd)
          coeff (outcome ∘ Prod.snd) := by
  classical
  obtain ⟨p, positive, sums, penalty⟩ := JointWitness.exists_non_cancelling_product k x y
    different coeff nonzero
  refine ⟨p, positive, sums, ?_⟩
  dsimp only
  apply sub_pos.mp
  have jointPositive (a : ∀ i, Level i) : 0 < JointWitness.jointMass p a :=
    Finset.prod_pos (fun i _ => positive i (a i))
  have jointNormalized : ∑ a, JointWitness.jointMass p a = 1 := by
    unfold JointWitness.jointMass
    rw [← Fintype.prod_sum (fun i z => p i z)]
    simp [sums]
  rw [finite_variance_gap _ jointPositive jointNormalized j S hj observe restricted coeff]
  exact penalty

/-- On a finite law the influence-function variance depends only on the
observable partition, so adjoining constant covariates changes nothing. -/
theorem finite_variance_same_partition {Ω C D : Type*} [Fintype Ω]
    [DecidableEq C] [DecidableEq D]
    (mass : Ω → ℝ) (act : Ω → Action) (coeff : Action → ℝ)
    (y : Ω → ℝ) (c : Ω → C) (d : Ω → D)
    (same : ∀ u v, c u = c v ↔ d u = d v) :
    adjustmentVariance mass act c coeff y = adjustmentVariance mass act d coeff y := by
  have cell (a : Action) (u : Ω) :
      cellMass mass act c a (c u) = cellMass mass act d a (d u) := by
    simp only [cellMass, same]
  have prop (a : Action) (u : Ω) :
      propensity mass act c a (c u) = propensity mass act d a (d u) := by
    simp only [propensity, cell, same]
  have reg (a : Action) (u : Ω) :
      regression mass act c y a (c u) = regression mass act d y a (d u) := by
    simp only [regression, cell, same]
  simp only [adjustmentVariance, adjustmentScore, meanFromRegression, prop, reg]

end NPAdjustment.JointParity

#print axioms NPAdjustment.JointParity.finite_variance_gap
#print axioms NPAdjustment.JointParity.finite_strict_product_variance
#print axioms NPAdjustment.JointParity.finite_variance_same_partition
