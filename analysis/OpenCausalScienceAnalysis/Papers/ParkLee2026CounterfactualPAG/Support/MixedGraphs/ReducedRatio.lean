import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! The algebraic implication used in Evidence, Appendix B, `lem:ratio`.
Coprimality means no common nonunit divisor, including in a multivariate ring. -/

namespace CtfLean.ReducedRatio
open MvPolynomial

variable {Coordinates Coeff : Type*} [Field Coeff] [CharZero Coeff]

omit [CharZero Coeff] in
private theorem degreeOf_pderiv_lt (p : MvPolynomial Coordinates Coeff) (coordinate : Coordinates)
    (hDerivative : pderiv coordinate p ≠ 0) :
    degreeOf coordinate (pderiv coordinate p) < degreeOf coordinate p := by
  have bound (m : Coordinates →₀ ℕ) (hm : m ∈ (pderiv coordinate p).support) :
      m coordinate < degreeOf coordinate p := by
    have h := mem_support_iff.mp hm
    rw [coeff_pderiv] at h
    have hMonomial := mem_support_iff.mpr (left_ne_zero_of_mul h)
    have hDegree := le_degreeOf_of_mem_support coordinate hMonomial
    simpa using hDegree
  have hPos : 0 < degreeOf coordinate p := by
    obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr
      (fun hEmpty => hDerivative (support_eq_empty.mp hEmpty))
    exact (Nat.zero_le _).trans_lt (bound m hm)
  exact (degreeOf_lt_iff hPos).mpr bound

private theorem notMem_vars_of_pderiv_eq_zero {p : MvPolynomial Coordinates Coeff}
    {coordinate : Coordinates} (hDerivative : pderiv coordinate p = 0) :
    coordinate ∉ p.vars := by
  classical
  intro hVar
  obtain ⟨m, hm, hCoordinate⟩ := (mem_vars_iff_mem_support coordinate).mp hVar
  have hExp : 0 < m coordinate := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hCoordinate)
  have hLe : Finsupp.single coordinate 1 ≤ m := by
    intro i
    by_cases hi : i = coordinate
    · subst i
      simpa using Nat.succ_le_of_lt hExp
    · simp [Finsupp.single_eq_of_ne hi]
  let pred := m - Finsupp.single coordinate 1
  have hRestore : pred + Finsupp.single coordinate 1 = m := tsub_add_cancel_of_le hLe
  have hZero : (pderiv coordinate p).coeff pred = (0 : MvPolynomial Coordinates Coeff).coeff pred := by
    rw [hDerivative]
  rw [coeff_pderiv, hRestore] at hZero
  exact (mul_ne_zero (mem_support_iff.mp hm)
    (by exact_mod_cast Nat.succ_ne_zero (pred coordinate))) hZero

theorem pderiv_ne_zero_of_mem_vars {p : MvPolynomial Coordinates Coeff}
    {coordinate : Coordinates} (used : coordinate ∈ p.vars) :
    pderiv coordinate p ≠ 0 :=
  fun zero => notMem_vars_of_pderiv_eq_zero zero used

omit [CharZero Coeff] in
private theorem pderiv_eq_zero_of_dvd {p : MvPolynomial Coordinates Coeff}
    (coordinate : Coordinates) (hp : p ≠ 0) (hDvd : p ∣ pderiv coordinate p) :
    pderiv coordinate p = 0 := by
  by_contra hDerivative
  obtain ⟨q, hMul⟩ := hDvd
  have hq : q ≠ 0 := by
    intro hq
    apply hDerivative
    rw [hMul, hq, mul_zero]
  have hLt := degreeOf_pderiv_lt p coordinate hDerivative
  rw [hMul, degreeOf_mul_eq hp hq] at hLt
  omega

/-- A stationary reduced fraction cannot contain the coordinate in either polynomial. -/
theorem reduced_ratio_omits_stationary_coordinate
    (coordinate : Coordinates) {numerator denominator : MvPolynomial Coordinates Coeff}
    (hNumerator : numerator ≠ 0) (hDenominator : denominator ≠ 0)
    (hCoprime : IsRelPrime numerator denominator)
    (hCross : pderiv coordinate numerator * denominator =
      numerator * pderiv coordinate denominator) :
    coordinate ∉ numerator.vars ∧ coordinate ∉ denominator.vars := by
  have numeratorDvd : numerator ∣ pderiv coordinate numerator * denominator := by
    rw [hCross]
    exact dvd_mul_right numerator _
  have denominatorDvd : denominator ∣ pderiv coordinate denominator * numerator := by
    rw [mul_comm, ← hCross]
    exact dvd_mul_left denominator _
  exact ⟨notMem_vars_of_pderiv_eq_zero
      (pderiv_eq_zero_of_dvd coordinate hNumerator (hCoprime.dvd_of_dvd_mul_right numeratorDvd)),
    notMem_vars_of_pderiv_eq_zero
      (pderiv_eq_zero_of_dvd coordinate hDenominator
        (hCoprime.symm.dvd_of_dvd_mul_right denominatorDvd))⟩

#print axioms reduced_ratio_omits_stationary_coordinate

end CtfLean.ReducedRatio
