module
public import OpenCausalScience.Papers.KarlssonEtAl2026.PseudoRisk

/-! Fixed-design one-parameter least squares on the paper's pseudo-outcomes.
The true CATE lies in the fitted class. Expectations use finite rational laws. -/

namespace OpenCausalScience.Papers.KarlssonEtAl2026.LinearPEHE

@[expose] public section

open OpenCausalScience.Probability
open OpenCausalScience.Papers.KarlssonEtAl2026.PseudoRisk

variable {Ω : Type}

def quadraticLoss (A B C delta : Rat) : Rat :=
  C + A * delta ^ 2 - 2 * B * delta

/-- The average is over fixed design rows; noise is the score minus the true CATE.
The fit changes the true coefficient by delta. -/
theorem squared_loss_as_quadratic (rows : FiniteLaw Ω) (x noise : Ω → Rat) (delta : Rat) :
    expectation rows (fun i => (noise i - delta * x i) ^ 2) =
      quadraticLoss (expectation rows (fun i => (x i) ^ 2))
        (expectation rows (fun i => x i * noise i))
        (expectation rows (fun i => (noise i) ^ 2)) delta := by
  calc
    _ = expectation rows
        (fun i => ((noise i) ^ 2 + delta ^ 2 * (x i) ^ 2) + (-2 * delta) * (x i * noise i)) := by
      apply congrArg (expectation rows)
      funext i
      grind
    _ = _ := by
      rw [expectation_add, expectation_add, expectation_scale, expectation_scale]
      unfold quadraticLoss
      grind

private theorem quadratic_loss_difference (A B C delta : Rat) (positive : 0 < A) :
    quadraticLoss A B C delta - quadraticLoss A B C (B / A) =
      A * (delta - B / A) ^ 2 := by
  have cancel := Rat.div_mul_cancel (a := B) (Rat.ne_of_gt positive)
  unfold quadraticLoss
  grind

private theorem sq_positive (x : Rat) (nonzero : x ≠ 0) : 0 < x ^ 2 := by
  by_cases hx : 0 < x
  · have h := Rat.mul_pos hx hx
    grind
  · have hn : 0 < -x := by grind
    have h := Rat.mul_pos hn hn
    grind

/-- B/A is the unique empirical risk minimizer for fixed A > 0. -/
theorem quadratic_minimizer (A B C delta : Rat) (positive : 0 < A) :
    quadraticLoss A B C delta ≤ quadraticLoss A B C (B / A) ↔ delta = B / A := by
  constructor
  · intro le
    by_cases eq : delta = B / A
    · exact eq
    · have nonzero : delta - B / A ≠ 0 := by grind
      have gap := Rat.mul_pos positive (sq_positive _ nonzero)
      rw [← quadratic_loss_difference A B C delta positive] at gap
      grind
  · intro eq
    rw [eq]
    exact Rat.le_refl

/-- At a fixed candidate delta the cross term is -2 delta B.
For a centered B, its variance scales by 4 delta squared. -/
theorem fixed_candidate_cross_term_variance (samples : FiniteLaw Ω) (B : Ω → Rat)
    (delta : Rat) (center : expectation samples B = 0) :
    variance samples (fun s => -2 * delta * B s) = 4 * delta ^ 2 * variance samples B := by
  have crossCenter : expectation samples (fun s => (-2 * delta) * B s) = 0 := by
    rw [expectation_scale, center, Rat.mul_zero]
  simp only [variance, crossCenter, center, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
  rw [← expectation_scale]
  apply congrArg (expectation samples)
  funext s
  grind

/-- If the fitted coefficient differs from the true coefficient by delta,
the true test error is the second moment of the test design times delta squared. -/
theorem squared_test_error (test : FiniteLaw Ω) (x : Ω → Rat) (delta : Rat) :
    expectation test (fun u => (delta * x u) ^ 2) =
      expectation test (fun u => (x u) ^ 2) * delta ^ 2 := by
  rw [Rat.mul_comm, ← expectation_scale]
  apply congrArg (expectation test)
  funext u
  grind

private theorem inverse_square (A : Rat) (positive : 0 < A) :
    (A ^ 2)⁻¹ = (A⁻¹) ^ 2 := by
  have inv := Rat.inv_mul_cancel A (Rat.ne_of_gt positive)
  have invSq := Rat.inv_mul_cancel (A ^ 2) (Rat.ne_of_gt (sq_positive A (Rat.ne_of_gt positive)))
  calc
    _ = (A ^ 2)⁻¹ * (A⁻¹ * A) ^ 2 := by rw [inv]; grind
    _ = ((A ^ 2)⁻¹ * A ^ 2) * (A⁻¹) ^ 2 := by grind
    _ = _ := by rw [invSq, Rat.one_mul]

/-- The test second moment T and the training design moment A are fixed.
B varies over training samples, with conditional mean zero. -/
theorem expected_squared_pehe_eq_variance (samples : FiniteLaw Ω) (B : Ω → Rat)
    (A T : Rat) (positive : 0 < A) (center : expectation samples B = 0) :
    expectation samples (fun s => T * (B s / A) ^ 2) = (T / A ^ 2) * variance samples B := by
  simp only [variance, center, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
  rw [← expectation_scale]
  apply congrArg (expectation samples)
  funext s
  simp only [Rat.div_def]
  rw [inverse_square A positive]
  grind

theorem expected_squared_pehe_le (samples : FiniteLaw Ω) (B₁ B₂ : Ω → Rat)
    (A T : Rat) (positive : 0 < A) (nonnegative : 0 ≤ T) (center₁ : expectation samples B₁ = 0)
    (center₂ : expectation samples B₂ = 0) (smaller : variance samples B₁ ≤ variance samples B₂) :
    expectation samples (fun s => T * (B₁ s / A) ^ 2) ≤
      expectation samples (fun s => T * (B₂ s / A) ^ 2) := by
  rw [expected_squared_pehe_eq_variance samples B₁ A T positive center₁,
    expected_squared_pehe_eq_variance samples B₂ A T positive center₂]
  apply Rat.mul_le_mul_of_nonneg_left smaller
  rw [Rat.div_def, inverse_square A positive]
  exact Rat.mul_nonneg nonnegative (sq_nonnegative _)

end

end OpenCausalScience.Papers.KarlssonEtAl2026.LinearPEHE
