import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
NP manuscript, Appendix "Finite distributions for strict comparisons",
eq:strict-contrast. Nonnegativity, exact equality, and avoidance of cancellation
for arbitrary finite action alphabets. These statements concern the coefficient,
independently of graph realization or the derivation of the variance formula.
-/

namespace NPAdjustment

open scoped BigOperators

variable {Action : Type*} [Fintype Action]

noncomputable def contrastPenalty (coeff p : Action → ℝ) : ℝ :=
  (∑ a, coeff a ^ 2 / p a) - (∑ a, coeff a) ^ 2

theorem contrastPenalty_sum_squares (coeff p : Action → ℝ)
    (hp : ∀ a, 0 < p a) (hnorm : ∑ a, p a = 1) :
    contrastPenalty coeff p =
      ∑ a, (coeff a - (∑ b, coeff b) * p a) ^ 2 / p a := by
  let total := ∑ b, coeff b
  change (∑ a, coeff a ^ 2 / p a) - total ^ 2 =
    ∑ a, (coeff a - total * p a) ^ 2 / p a
  symm
  calc
    _ = ∑ a, (coeff a ^ 2 / p a - (2 * total) * coeff a + total ^ 2 * p a) := by
      apply Finset.sum_congr rfl
      intro a _
      field_simp [ne_of_gt (hp a)]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hnorm]
      change (∑ a, coeff a ^ 2 / p a) - (2 * total) * total + total ^ 2 * 1 =
        (∑ a, coeff a ^ 2 / p a) - total ^ 2
      ring

theorem contrastPenalty_nonneg (coeff p : Action → ℝ)
    (hp : ∀ a, 0 < p a) (hnorm : ∑ a, p a = 1) :
    0 ≤ contrastPenalty coeff p := by
  rw [contrastPenalty_sum_squares coeff p hp hnorm]
  exact Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (le_of_lt (hp a))

theorem contrastPenalty_pos_of_mismatch (coeff p : Action → ℝ)
    (hp : ∀ a, 0 < p a) (hnorm : ∑ a, p a = 1)
    (hmismatch : ∃ a, coeff a ≠ (∑ b, coeff b) * p a) :
    0 < contrastPenalty coeff p := by
  rw [contrastPenalty_sum_squares coeff p hp hnorm]
  apply Finset.sum_pos'
  · exact fun a _ => div_nonneg (sq_nonneg _) (le_of_lt (hp a))
  · obtain ⟨a, ha⟩ := hmismatch
    exact ⟨a, Finset.mem_univ a, div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ha)) (hp a)⟩

theorem contrastPenalty_zero_iff (coeff p : Action → ℝ)
    (hp : ∀ a, 0 < p a) (hnorm : ∑ a, p a = 1) :
    contrastPenalty coeff p = 0 ↔ ∀ a, coeff a = (∑ b, coeff b) * p a := by
  constructor
  · intro h a
    by_contra ha
    exact (ne_of_gt (contrastPenalty_pos_of_mismatch coeff p hp hnorm ⟨a, ha⟩)) h
  · intro h
    rw [contrastPenalty_sum_squares coeff p hp hnorm]
    have hzero : ∀ a, coeff a - (∑ b, coeff b) * p a = 0 := fun a => sub_eq_zero.mpr (h a)
    simp [hzero]

theorem contrastPenalty_pos_sum_zero (coeff p : Action → ℝ)
    (hp : ∀ a, 0 < p a) (hnorm : ∑ a, p a = 1)
    (hsum : ∑ a, coeff a = 0) (hnz : ∃ a, coeff a ≠ 0) :
    0 < contrastPenalty coeff p := by
  apply contrastPenalty_pos_of_mismatch coeff p hp hnorm
  simpa [hsum] using hnz

/-- For a nonzero fixed contrast, an unrestricted positive treatment law
can avoid its at-most-one cancellation law. -/
theorem exists_non_cancelling_treatment_law [Nontrivial Action]
    (coeff : Action → ℝ) (hnz : ∃ a, coeff a ≠ 0) :
    ∃ p : Action → ℝ, (∀ a, 0 < p a) ∧ (∑ a, p a = 1) ∧
      0 < contrastPenalty coeff p := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne Action
  let p : Action → ℝ := fun _ => (Fintype.card Action : ℝ)⁻¹
  have hCard : (0 : ℝ) < Fintype.card Action := Nat.cast_pos.mpr Fintype.card_pos
  have hp : ∀ a, 0 < p a := fun _ => inv_pos.mpr hCard
  have hps : ∑ a, p a = 1 := by
    simp [p, nsmul_eq_mul, ne_of_gt hCard]
  let q : Action → ℝ := fun k =>
    p k + (if k = i then p j / 2 else 0) - (if k = j then p j / 2 else 0)
  have hq : ∀ a, 0 < q a := by
    intro a
    by_cases hai : a = i
    · subst a
      simp only [q, ite_true, hij, ite_false, sub_zero]
      linarith [hp i, hp j]
    · by_cases haj : a = j
      · subst a
        simp only [q, hai, ite_false, ite_true, add_zero]
        linarith [hp j]
      · simpa [q, hai, haj] using hp a
  have hqs : ∑ a, q a = 1 := by
    simp [q, Finset.sum_sub_distrib, Finset.sum_add_distrib, hps]
  by_cases hpp : 0 < contrastPenalty coeff p
  · exact ⟨p, hp, hps, hpp⟩
  · refine ⟨q, hq, hqs, ?_⟩
    have hPZero : contrastPenalty coeff p = 0 :=
      le_antisymm (le_of_not_gt hpp) (contrastPenalty_nonneg coeff p hp hps)
    have hpShape := (contrastPenalty_zero_iff coeff p hp hps).1 hPZero
    let total := ∑ b, coeff b
    have ht : total ≠ 0 := by
      intro ht
      obtain ⟨a, ha⟩ := hnz
      exact ha (by simpa [total, ht] using hpShape a)
    apply contrastPenalty_pos_of_mismatch coeff q hq hqs
    refine ⟨i, ?_⟩
    intro hSame
    have heq : p i = q i := mul_left_cancel₀ ht ((hpShape i).symm.trans hSame)
    simp only [q, ite_true, hij, ite_false, sub_zero] at heq
    linarith [hp j]

end NPAdjustment

#print axioms NPAdjustment.contrastPenalty_sum_squares
#print axioms NPAdjustment.contrastPenalty_zero_iff
#print axioms NPAdjustment.contrastPenalty_pos_sum_zero
#print axioms NPAdjustment.exists_non_cancelling_treatment_law
