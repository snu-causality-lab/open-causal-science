import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Variables

/-! Weighted argument-variable degree. The top weighted pieces of a
product cannot cancel in a polynomial ring over an integral domain. -/

namespace CtfLean.WeightedPolynomialDegrees

open MvPolynomial Finsupp
open scoped BigOperators Pointwise

section Degree

variable {I K : Type*} [CommSemiring K]

theorem degree_le_iff (w : I → ℕ) (p : MvPolynomial I K) (n : ℕ) :
    p.weightedTotalDegree w ≤ n ↔ ∀ d ∈ p.support, weight w d ≤ n := by
  simp only [weightedTotalDegree, Finset.sup_le_iff]

theorem degree_add_le (w : I → ℕ) (p q : MvPolynomial I K) :
    (p + q).weightedTotalDegree w ≤ max (p.weightedTotalDegree w) (q.weightedTotalDegree w) := by
  classical
  apply (degree_le_iff _ _ _).mpr
  intro d inSum
  rcases Finset.mem_union.mp (MvPolynomial.support_add inSum) with inP | inQ
  · exact (le_weightedTotalDegree w inP).trans (le_max_left _ _)
  · exact (le_weightedTotalDegree w inQ).trans (le_max_right _ _)

theorem degree_mul_le (w : I → ℕ) (p q : MvPolynomial I K) :
    (p * q).weightedTotalDegree w ≤ p.weightedTotalDegree w + q.weightedTotalDegree w := by
  classical
  apply (degree_le_iff _ _ _).mpr
  intro d hd
  obtain ⟨e, he, f, hf, rfl⟩ := Finset.mem_add.mp (support_mul p q hd)
  rw [map_add]
  exact Nat.add_le_add (le_weightedTotalDegree w he) (le_weightedTotalDegree w hf)

theorem degree_sum_le {J : Type*} (w : I → ℕ) (js : Finset J) (p : J → MvPolynomial I K)
    (n : ℕ) (within : ∀ j ∈ js, (p j).weightedTotalDegree w ≤ n) :
    (∑ j ∈ js, p j).weightedTotalDegree w ≤ n := by
  classical
  induction js using Finset.induction_on with
  | empty => simp [weightedTotalDegree_zero]
  | insert j js absent ih =>
    rw [Finset.sum_insert absent]
    exact (degree_add_le _ _ _).trans (max_le_iff.mpr
      ⟨within j (Finset.mem_insert_self _ _),
       ih (fun k hk => within k (Finset.mem_insert_of_mem hk))⟩)

theorem degree_C (w : I → ℕ) (c : K) :
    (C (σ := I) c).weightedTotalDegree w = 0 := by
  classical
  by_cases h : c = 0 <;> simp [weightedTotalDegree, support_C, h]

theorem degree_prod_le {J : Type*} (w : I → ℕ) (js : Finset J) (p : J → MvPolynomial I K)
    (n : J → ℕ) (within : ∀ j ∈ js, (p j).weightedTotalDegree w ≤ n j) :
    (∏ j ∈ js, p j).weightedTotalDegree w ≤ ∑ j ∈ js, n j := by
  classical
  induction js using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, Finset.sum_empty, map_one] using
      (degree_C w (1 : K)).le
  | insert j js absent ih =>
    rw [Finset.prod_insert absent, Finset.sum_insert absent]
    exact (degree_mul_le _ _ _).trans (Nat.add_le_add
      (within j (Finset.mem_insert_self _ _))
      (ih (fun k hk => within k (Finset.mem_insert_of_mem hk))))

theorem degree_X [Nontrivial K] (w : I → ℕ) (i : I) :
    (X i : MvPolynomial I K).weightedTotalDegree w = w i := by
  classical
  simp [weightedTotalDegree, support_X, weight_single]

private theorem top_component_product (w : I → ℕ) (p q : MvPolynomial I K) :
    weightedHomogeneousComponent w (p.weightedTotalDegree w + q.weightedTotalDegree w) (p * q) =
      weightedHomogeneousComponent w (p.weightedTotalDegree w) p *
      weightedHomogeneousComponent w (q.weightedTotalDegree w) q := by
  classical
  ext1 d
  rw [coeff_weightedHomogeneousComponent]
  by_cases total : weight w d = p.weightedTotalDegree w + q.weightedTotalDegree w
  · rw [ite_eq_left total, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro pair inDiagonal
    have sumExponent : pair.1 + pair.2 = d := Finset.mem_antidiagonal.mp inDiagonal
    by_cases left : p.coeff pair.1 = 0
    · simp [coeff_weightedHomogeneousComponent, left]
    by_cases right : q.coeff pair.2 = 0
    · simp [coeff_weightedHomogeneousComponent, right]
    have leftLe := le_weightedTotalDegree w (MvPolynomial.mem_support_iff.mpr left)
    have rightLe := le_weightedTotalDegree w (MvPolynomial.mem_support_iff.mpr right)
    have sumWeight : weight w pair.1 + weight w pair.2 =
        p.weightedTotalDegree w + q.weightedTotalDegree w := by
      rw [← map_add, sumExponent, total]
    have leftAt : weight w pair.1 = p.weightedTotalDegree w := by omega
    have rightAt : weight w pair.2 = q.weightedTotalDegree w := by omega
    simp [coeff_weightedHomogeneousComponent, leftAt, rightAt]
  · rw [ite_eq_right total, coeff_mul]
    symm
    apply Finset.sum_eq_zero
    intro pair inDiagonal
    have sumExponent : pair.1 + pair.2 = d := Finset.mem_antidiagonal.mp inDiagonal
    by_cases leftAt : weight w pair.1 = p.weightedTotalDegree w
    · have notRight : weight w pair.2 ≠ q.weightedTotalDegree w := by
        intro rightAt
        apply total
        rw [← sumExponent, map_add, leftAt, rightAt]
      simp [coeff_weightedHomogeneousComponent, leftAt, notRight]
    · simp [coeff_weightedHomogeneousComponent, leftAt]

private theorem top_component_ne_zero (w : I → ℕ) {p : MvPolynomial I K}
    (nonzero : p ≠ 0) :
    weightedHomogeneousComponent w (p.weightedTotalDegree w) p ≠ 0 := by
  classical
  have support_nonempty := support_nonempty.mpr nonzero
  obtain ⟨d, inP, top⟩ := Finset.exists_mem_eq_sup p.support support_nonempty (weight w)
  intro zero
  have atD : (weightedHomogeneousComponent w (p.weightedTotalDegree w) p).coeff d = 0 := by
    rw [zero]; rfl
  change p.weightedTotalDegree w = weight w d at top
  rw [coeff_weightedHomogeneousComponent, ite_eq_left top.symm] at atD
  exact (MvPolynomial.mem_support_iff.mp inP) atD

theorem degree_mul_eq [IsDomain K] (w : I → ℕ) {p q : MvPolynomial I K}
    (pNonzero : p ≠ 0) (qNonzero : q ≠ 0) :
    (p * q).weightedTotalDegree w = p.weightedTotalDegree w + q.weightedTotalDegree w := by
  apply le_antisymm (degree_mul_le _ _ _)
  by_contra impossible
  have below := Nat.lt_of_not_ge impossible
  have topZero := weightedHomogeneousComponent_eq_zero
    (w := w) (p.weightedTotalDegree w + q.weightedTotalDegree w) (p * q) below
  rw [top_component_product] at topZero
  exact mul_ne_zero (top_component_ne_zero w pNonzero) (top_component_ne_zero w qNonzero) topZero

end Degree

section Scope

variable {I V K : Type*} [DecidableEq V] [CommSemiring K]

def argumentWeight (scope : I → Finset V) (v : V) (i : I) : ℕ :=
  if v ∈ scope i then 1 else 0

theorem positive_degree_of_variable (scope : I → Finset V) (v : V)
    {p : MvPolynomial I K} {i : I} (used : i ∈ p.vars) (inScope : v ∈ scope i) :
    0 < p.weightedTotalDegree (argumentWeight scope v) := by
  classical
  obtain ⟨d, inP, present⟩ := (mem_vars_iff_mem_support i).mp used
  apply lt_of_lt_of_le ?_ (le_weightedTotalDegree _ inP)
  rw [weight_apply, Finsupp.sum]
  have summand : 0 < d i • argumentWeight scope v i := by
    simpa [argumentWeight, inScope] using Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp present)
  exact summand.trans_le (Finset.single_le_sum (fun j _ => Nat.zero_le (d j • argumentWeight scope v j)) present)

/-- Factors of a polynomial of argument-wise degree at most one use
disjoint argument-variable scopes. -/
theorem disjoint_scopes_of_bounded_product [IsDomain K] (scope : I → Finset V)
    {p q : MvPolynomial I K} (pNonzero : p ≠ 0) (qNonzero : q ≠ 0)
    (bound : ∀ v, (p * q).weightedTotalDegree (argumentWeight scope v) ≤ 1)
    {i j : I} (usedLeft : i ∈ p.vars) (usedRight : j ∈ q.vars) :
    Disjoint (scope i) (scope j) := by
  apply Finset.disjoint_left.mpr
  intro v left right
  have hp := positive_degree_of_variable scope v usedLeft left
  have hq := positive_degree_of_variable scope v usedRight right
  have impossible := bound v
  rw [degree_mul_eq _ pNonzero qNonzero] at impossible
  omega

end Scope

#print axioms degree_mul_eq
#print axioms disjoint_scopes_of_bounded_product

end CtfLean.WeightedPolynomialDegrees
