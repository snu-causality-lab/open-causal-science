import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CoprimeReduction
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Multiset.UnionInter

/-! Cancel equal factors with multiplicity and test the remaining factors
separately. Associates of these factors must have the same label. -/

namespace CtfLean.NormalizedFactorCancellation

universe u v

variable {Event : Type u} {R : Type v} [CommMonoid R]

def factorProduct (factor : Event → R) (events : Multiset Event) : R :=
  (events.map factor).prod

@[simp]
theorem factorProduct_zero (factor : Event → R) : factorProduct factor 0 = 1 := by
  simp [factorProduct]

@[simp]
theorem factorProduct_cons (factor : Event → R) (event : Event) (rest : Multiset Event) :
    factorProduct factor (event ::ₘ rest) = factor event * factorProduct factor rest := by
  simp [factorProduct]

@[simp]
theorem factorProduct_add (factor : Event → R) (left right : Multiset Event) :
    factorProduct factor (left + right) = factorProduct factor left * factorProduct factor right := by
  simp [factorProduct]

theorem product_inter_mul_sub [DecidableEq Event] (factor : Event → R) (left right : Multiset Event) :
    factorProduct factor left =
      factorProduct factor (left ∩ right) * factorProduct factor (left - right) := by
  rw [← factorProduct_add, add_comm, Multiset.sub_add_inter]

theorem disjoint_residuals [DecidableEq Event] (left right : Multiset Event) :
    Disjoint (left - right) (right - left) := by
  apply Multiset.disjoint_left.mpr
  intro event inLeft inRight
  have first := Multiset.count_pos.mpr inLeft
  have second := Multiset.count_pos.mpr inRight
  simp only [Multiset.count_sub] at first second
  omega

section RelativePrimality

variable [DecompositionMonoid R]

private theorem relPrime_of_factors_right (factor : Event → R) (p : R)
    (events : Multiset Event) (each : ∀ event ∈ events, IsRelPrime p (factor event)) :
    IsRelPrime p (factorProduct factor events) := by
  induction events using Multiset.induction_on with
  | empty => simpa only [factorProduct_zero] using isRelPrime_one_right
  | cons event rest ih =>
    rw [factorProduct_cons]
    exact (each event (Multiset.mem_cons_self _ _)).mul_right
      (ih (fun other member => each other (Multiset.mem_cons_of_mem member)))

theorem relPrime_of_factors (factor : Event → R) (left right : Multiset Event)
    (each : ∀ a ∈ left, ∀ b ∈ right, IsRelPrime (factor a) (factor b)) :
    IsRelPrime (factorProduct factor left) (factorProduct factor right) := by
  induction left using Multiset.induction_on with
  | empty => simpa only [factorProduct_zero] using isRelPrime_one_left
  | cons event rest ih =>
    rw [factorProduct_cons]
    exact (relPrime_of_factors_right factor (factor event) right
      (each event (Multiset.mem_cons_self _ _))).mul_left
      (ih (fun other member => each other (Multiset.mem_cons_of_mem member)))

theorem relPrime_after_cancelling [DecidableEq Event] (factor : Event → R)
    (left right : Multiset Event) (leftIrreducible : ∀ a ∈ left, Irreducible (factor a))
    (rightIrreducible : ∀ b ∈ right, Irreducible (factor b))
    (normal : ∀ a ∈ left, ∀ b ∈ right, Associated (factor a) (factor b) → a = b) :
    IsRelPrime (factorProduct factor (left - right)) (factorProduct factor (right - left)) := by
  apply relPrime_of_factors
  intro a inLeft b inRight
  have originalLeft := Multiset.mem_of_le (Multiset.sub_le_self left right) inLeft
  have originalRight := Multiset.mem_of_le (Multiset.sub_le_self right left) inRight
  have irreducibleLeft := leftIrreducible a originalLeft
  have irreducibleRight := rightIrreducible b originalRight
  apply irreducibleLeft.isRelPrime_iff_not_dvd.mpr
  intro divides
  have same := normal a originalLeft b originalRight
    (irreducibleLeft.associated_of_dvd irreducibleRight divides)
  exact (Multiset.disjoint_left.mp (disjoint_residuals left right)) inLeft (same.symm ▸ inRight)

end RelativePrimality

section PolynomialSupport

open MvPolynomial

variable {Coordinate K : Type*} [CommSemiring K] [IsDomain K]

theorem factorProduct_ne_zero (factor : Event → MvPolynomial Coordinate K) (events : Multiset Event)
    (nonzero : ∀ a ∈ events, factor a ≠ 0) : factorProduct factor events ≠ 0 := by
  induction events using Multiset.induction_on with
  | empty => simp
  | cons event rest ih =>
    rw [factorProduct_cons]
    exact mul_ne_zero (nonzero event (Multiset.mem_cons_self _ _))
      (ih (fun other member => nonzero other (Multiset.mem_cons_of_mem member)))

private theorem mem_vars_mul_iff_of_ne_zero (coordinate : Coordinate)
    {p q : MvPolynomial Coordinate K} (hp : p ≠ 0) (hq : q ≠ 0) :
    coordinate ∈ (p * q).vars ↔ coordinate ∈ p.vars ∨ coordinate ∈ q.vars := by
  simp only [mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_eq hp hq]
  omega

theorem factorProduct_uses_allowed_iff
    (factor : Event → MvPolynomial Coordinate K) (events : Multiset Event)
    (nonzero : ∀ a ∈ events, factor a ≠ 0) (allowed : Coordinate → Prop) :
    (∀ i ∈ (factorProduct factor events).vars, allowed i) ↔
      ∀ a ∈ events, ∀ i ∈ (factor a).vars, allowed i := by
  induction events using Multiset.induction_on with
  | empty => simp
  | cons first rest ih =>
    have firstNonzero := nonzero first (Multiset.mem_cons_self _ _)
    have restNonzero (a : Event) (member : a ∈ rest) : factor a ≠ 0 :=
      nonzero a (Multiset.mem_cons_of_mem member)
    rw [factorProduct_cons]
    simp only [mem_vars_mul_iff_of_ne_zero _ firstNonzero (factorProduct_ne_zero factor rest restNonzero),
      or_imp, forall_and, ih restNonzero, Multiset.mem_cons]
    simp

#print axioms product_inter_mul_sub
#print axioms relPrime_after_cancelling
#print axioms factorProduct_uses_allowed_iff

end PolynomialSupport

end CtfLean.NormalizedFactorCancellation
