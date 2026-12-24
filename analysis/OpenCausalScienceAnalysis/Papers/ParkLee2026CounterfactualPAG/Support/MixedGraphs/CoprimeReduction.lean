import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ReducedRatio
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-! Extract the common polynomial factor without changing the original
denominator whose nonvanishing defines the conditional target. -/

namespace CtfLean.CoprimeReduction

theorem exists_reduced_polynomial_pair {I K : Type} [Field K] (p q : MvPolynomial I K)
    (nonzeroNumerator : p ≠ 0) (nonzeroDenominator : q ≠ 0) :
    ∃ common numerator denominator : MvPolynomial I K,
      p = common * numerator ∧ q = common * denominator ∧
      numerator ≠ 0 ∧ common * denominator ≠ 0 ∧ IsRelPrime numerator denominator := by
  let _ := UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial I K)
  obtain ⟨a, b, pEq, qEq, unitGcd⟩ := extract_gcd p q
  refine ⟨gcd p q, a, b, pEq, qEq, ?_, fun zero => nonzeroDenominator (qEq.trans zero), ?_⟩
  · intro zero
    exact nonzeroNumerator (pEq.trans (by rw [zero, mul_zero]))
  · intro common dividesA dividesB
    exact isUnit_of_dvd_unit (dvd_gcd dividesA dividesB) unitGcd

#print axioms exists_reduced_polynomial_pair

end CtfLean.CoprimeReduction
