import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.WeightedPolynomialDegrees
import Mathlib.Algebra.MvPolynomial.Monad

/-! Specializing some coordinates to zero deletes monomials. If the
weighted degree of a product is preserved, that of each factor is too. -/

namespace CtfLean.ZeroSpecializationDegrees

open MvPolynomial WeightedPolynomialDegrees
open scoped BigOperators

variable {I K : Type*} [CommSemiring K]

noncomputable def zeroSpecialize (keep : I → Prop) : MvPolynomial I K →ₐ[K] MvPolynomial I K := by
  classical
  exact bind₁ (fun i => if keep i then X i else 0)

theorem zeroSpecialize_monomial (keep : I → Prop) (m : I →₀ ℕ) (c : K) :
    zeroSpecialize keep (monomial m c) =
      (by classical exact if ∀ i ∈ m.support, keep i then monomial m c else 0) := by
  classical
  unfold zeroSpecialize
  rw [bind₁_monomial]
  by_cases retained : ∀ i ∈ m.support, keep i
  · rw [ite_eq_left retained, monomial_eq]
    unfold Finsupp.prod
    congr 1
    exact Finset.prod_congr rfl (fun i present => by rw [ite_eq_left (retained i present)])
  · rw [ite_eq_right retained]
    obtain ⟨i, present, discarded⟩ : ∃ i ∈ m.support, ¬ keep i := by
      by_contra none
      apply retained
      intro i present
      by_contra h
      exact none ⟨i, present, h⟩
    have gone : (if keep i then X (R := K) i else 0) ^ m i = 0 := by
      rw [ite_eq_right discarded, zero_pow (Finsupp.mem_support_iff.mp present)]
    rw [Finset.prod_eq_zero present gone, mul_zero]

theorem support_zeroSpecialize (keep : I → Prop) (p : MvPolynomial I K) :
    (zeroSpecialize keep p).support ⊆ p.support := by
  classical
  intro d present
  have expanded : zeroSpecialize keep p =
      ∑ m ∈ p.support, zeroSpecialize keep (monomial m (p.coeff m)) := by
    rw [← map_sum, ← p.as_sum]
  rw [expanded] at present
  obtain ⟨m, inP, inM⟩ := Finset.mem_biUnion.mp (support_sum present)
  rw [zeroSpecialize_monomial] at inM
  split at inM
  · have sumCoeff : p.coeff m ≠ 0 := mem_support_iff.mp inP
    rw [support_monomial, ite_eq_right sumCoeff, Finset.mem_singleton] at inM
    exact inM.symm ▸ inP
  · simp at inM

theorem degree_zeroSpecialize_le (keep : I → Prop) (w : I → ℕ) (p : MvPolynomial I K) :
    (zeroSpecialize keep p).weightedTotalDegree w ≤ p.weightedTotalDegree w :=
  (degree_le_iff _ _ _).mpr (fun _ present => le_weightedTotalDegree _ (support_zeroSpecialize _ _ present))

theorem factor_degrees_preserved [IsDomain K] (keep : I → Prop) (w : I → ℕ)
    (p q : MvPolynomial I K) (nonzero : zeroSpecialize keep (p * q) ≠ 0)
    (preserved : (zeroSpecialize keep (p * q)).weightedTotalDegree w = (p * q).weightedTotalDegree w) :
    (zeroSpecialize keep p).weightedTotalDegree w = p.weightedTotalDegree w ∧
      (zeroSpecialize keep q).weightedTotalDegree w = q.weightedTotalDegree w := by
  have pNonzero : p ≠ 0 := by
    intro h
    simp [h] at nonzero
  have qNonzero : q ≠ 0 := by
    intro h
    simp [h] at nonzero
  have imageP : zeroSpecialize keep p ≠ 0 := by
    intro h
    rw [map_mul, h, zero_mul] at nonzero
    exact nonzero rfl
  have imageQ : zeroSpecialize keep q ≠ 0 := by
    intro h
    rw [map_mul, h, mul_zero] at nonzero
    exact nonzero rfl
  rw [map_mul, degree_mul_eq w imageP imageQ, degree_mul_eq w pNonzero qNonzero] at preserved
  have leP := degree_zeroSpecialize_le keep w p
  have leQ := degree_zeroSpecialize_le keep w q
  omega

#print axioms support_zeroSpecialize
#print axioms factor_degrees_preserved

end CtfLean.ZeroSpecializationDegrees
