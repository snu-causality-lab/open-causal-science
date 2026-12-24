import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LocalResponseTables

/-!
Explicit finite uniform reference law and centered primal/dual contrasts.
One distinguished response is omitted from the index set.
-/

namespace CtfLean.UniformCenteredBasis

open LocalResponseTables
open scoped BigOperators

variable {Response K : Type*} [Fintype Response] [DecidableEq Response]
variable [Field K] [CharZero K]

abbrev Index (base : Response) := {r : Response // r ≠ base}

omit [DecidableEq Response] in
theorem index_nonempty (base : Response) (at_least_two : 1 < Fintype.card Response) :
    Nonempty (Index base) := by
  classical
  by_cases exists_other : ∃ r : Response, r ≠ base
  · obtain ⟨r, different⟩ := exists_other
    exact ⟨⟨r, different⟩⟩
  · have all : ∀ r : Response, r = base := by
      intro r
      by_cases same : r = base
      · exact same
      · exact False.elim (exists_other ⟨r, same⟩)
    have singleton : (Finset.univ : Finset Response) = {base} := by
      ext r
      simp [all r]
    have one : Fintype.card Response = 1 := by
      rw [← Finset.card_univ, singleton, Finset.card_singleton]
    rw [one] at at_least_two
    exact False.elim ((Nat.lt_irrefl _) at_least_two)

def uniform (_ : Response) : K := (Fintype.card Response : K)⁻¹

def indicator (atom response : Response) : K := if response = atom then 1 else 0

def primal (base : Response) (index : Index base) (response : Response) : K :=
  indicator index.val response - uniform response

def dual (base : Response) (index : Index base) (response : Response) : K :=
  (Fintype.card Response : K) * (indicator index.val response - indicator base response)

omit [DecidableEq Response] in
private theorem card_ne_zero (base : Response) : (Fintype.card Response : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr ((Fintype.card_pos_iff.mpr ⟨base⟩).ne')

omit [DecidableEq Response] in
theorem uniform_total (base : Response) : ∑ r : Response, (uniform r : K) = 1 := by
  simpa only [uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    mul_inv_cancel₀ (card_ne_zero (K := K) base)

omit [DecidableEq Response] [CharZero K] in
private theorem mean_sub (mass f g : Response → K) :
    expectation mass (fun r => f r - g r) = expectation mass f - expectation mass g := by
  simp only [expectation, mul_sub, Finset.sum_sub_distrib]

omit [DecidableEq Response] [CharZero K] in
private theorem mean_scale (mass f : Response → K) (scalar : K) :
    expectation mass (fun r => scalar * f r) = scalar * expectation mass f := by
  unfold expectation
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun r _ => mul_left_comm _ _ _)

omit [DecidableEq Response] [CharZero K] in
private theorem mean_const (mass : Response → K) (scalar : K) :
    expectation mass (fun _ => scalar) = (∑ r, mass r) * scalar := by
  unfold expectation
  rw [Finset.sum_mul]

omit [CharZero K] in
private theorem mean_indicator_mul (mass observable : Response → K) (atom : Response) :
    expectation mass (fun r => observable r * indicator atom r) = mass atom * observable atom := by
  simp only [expectation, indicator, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [CharZero K] in
private theorem mean_indicator (mass : Response → K) (atom : Response) :
    expectation mass (indicator atom) = mass atom := by
  simpa only [one_mul, mul_one] using mean_indicator_mul mass (fun _ => 1) atom

theorem primal_centered (base : Response) (index : Index base) :
    expectation (uniform : Response → K) (primal base index) = 0 := by
  unfold primal
  rw [mean_sub, mean_indicator]
  change (uniform index.val : K) -
    expectation (uniform : Response → K) (fun _ => (Fintype.card Response : K)⁻¹) = 0
  rw [mean_const, uniform_total base, one_mul]
  exact sub_self _

omit [CharZero K] in
theorem dual_centered (base : Response) (index : Index base) :
    expectation (uniform : Response → K) (dual base index) = 0 := by
  unfold dual
  rw [mean_scale, mean_sub, mean_indicator, mean_indicator]
  change (Fintype.card Response : K) *
      ((Fintype.card Response : K)⁻¹ - (Fintype.card Response : K)⁻¹) = 0
  rw [sub_self, mul_zero]

/-- Applying a dual contrast to any observable subtracts its base value
from its value at the indexed response. -/
theorem dual_reads_difference (base : Response) (index : Index base) (observable : Response → K) :
    expectation (uniform : Response → K) (fun r => observable r * dual base index r) =
      observable index.val - observable base := by
  have pointwise :
      (fun r => observable r * dual base index r) =
        (fun r => (Fintype.card Response : K) *
          (observable r * indicator index.val r - observable r * indicator base r)) := by
    funext r
    unfold dual
    ring
  rw [pointwise, mean_scale, mean_sub, mean_indicator_mul, mean_indicator_mul]
  unfold uniform
  rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ (card_ne_zero (K := K) base), one_mul]

theorem dual_pairing (base : Response) (left right : Index base) :
    expectation (uniform : Response → K) (fun r => primal base left r * dual base right r) =
      if left = right then 1 else 0 := by
  rw [dual_reads_difference]
  have distinct_from_base : base ≠ left.val := left.property.symm
  unfold primal indicator uniform
  simp only [ite_eq_right distinct_from_base]
  by_cases same : left = right
  · subst right
    simp only [zero_sub, sub_neg_eq_add, sub_add_cancel]
  · have values_different : right.val ≠ left.val := fun eq => same (Subtype.ext eq.symm)
    simp only [ite_eq_right values_different, ite_eq_right same, sub_self]

omit [CharZero K] in
private theorem sum_without_base (base : Response) (f : Response → K) (base_zero : f base = 0) :
    (∑ r : Index base, f r.val) = ∑ r, f r := by
  let others := (Finset.univ : Finset Response).erase base
  have membership (r : Response) : r ∈ others ↔ r ≠ base := by
    simp [others]
  rw [← Finset.sum_subtype others membership f]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro r _ excluded
  have same : r = base := by
    by_cases different : r = base
    · exact different
    · exact False.elim (excluded ((membership r).mpr different))
  simpa only [same] using base_zero

/-- Together with the constant, the primal contrasts span every observable.
The coefficients are its mean and its differences from the base response. -/
theorem observable_expansion (base : Response) (observable : Response → K) (r : Response) :
    observable r = expectation (uniform : Response → K) observable +
      ∑ index : Index base, (observable index.val - observable base) * primal base index r := by
  let difference (x : Response) := observable x - observable base
  have difference_zero : difference base = 0 := sub_self _
  have selected :
      (∑ index : Index base, difference index.val * indicator index.val r) = difference r := by
    rw [sum_without_base base (fun x => difference x * indicator x r) (by rw [difference_zero, zero_mul])]
    simp only [indicator, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have weighted :
      (∑ index : Index base, difference index.val * uniform r) =
        expectation (uniform : Response → K) observable - observable base := by
    rw [← Finset.sum_mul, sum_without_base base difference difference_zero, Finset.sum_mul]
    calc
      _ = expectation (uniform : Response → K) difference := by
        unfold expectation
        apply Finset.sum_congr rfl
        intro x _
        exact mul_comm (difference x) (uniform x)
      _ = _ := by
        simp only [difference, mean_sub, mean_const, uniform_total base, one_mul]
  change observable r = expectation (uniform : Response → K) observable +
    ∑ index : Index base, difference index.val * primal base index r
  simp only [primal, mul_sub, Finset.sum_sub_distrib, selected, weighted, difference]
  ring

section Positivity

variable [LinearOrder K] [IsStrictOrderedRing K]

omit [DecidableEq Response] [CharZero K] in
theorem uniform_positive (base : Response) (r : Response) : 0 < (uniform r : K) := by
  unfold uniform
  exact inv_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨base⟩))

end Positivity

#print axioms uniform_total
#print axioms uniform_positive
#print axioms index_nonempty
#print axioms primal_centered
#print axioms dual_centered
#print axioms dual_pairing
#print axioms observable_expansion

end CtfLean.UniformCenteredBasis
