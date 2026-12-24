import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ZeroSpecializationDegrees
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace CtfLean.DerivativeVariableSupport

open MvPolynomial ZeroSpecializationDegrees

variable {I K : Type*} [CommSemiring K]

theorem pderiv_vars_subset (axis : I) (p : MvPolynomial I K) :
    (pderiv axis p).vars ⊆ p.vars := by
  classical
  intro i used
  obtain ⟨m, present, exponent⟩ := (mem_vars_iff_mem_support i).mp used
  refine (mem_vars_iff_mem_support i).mpr ⟨m + Finsupp.single axis 1, ?_, ?_⟩
  · apply mem_support_iff.mpr
    intro noCoeff
    have derivative := mem_support_iff.mp present
    rw [coeff_pderiv, noCoeff, zero_mul] at derivative
    exact derivative rfl
  · have positive := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp exponent)
    rw [Finsupp.mem_support_iff, Finsupp.add_apply]
    omega

theorem zeroSpecialize_vars_subset (keep : I → Prop) (p : MvPolynomial I K) :
    (zeroSpecialize keep p).vars ⊆ p.vars := by
  intro i used
  obtain ⟨m, present, exponent⟩ := (mem_vars_iff_mem_support i).mp used
  exact (mem_vars_iff_mem_support i).mpr ⟨m, support_zeroSpecialize keep p present, exponent⟩

theorem mixed_partial_of_separate_factors (left right : I) (p q : MvPolynomial I K)
    (rightAbsent : right ∉ p.vars) (leftAbsent : left ∉ q.vars) :
    pderiv right (pderiv left (p * q)) = pderiv left p * pderiv right q := by
  rw [pderiv_mul, pderiv_eq_zero_of_notMem_vars leftAbsent, mul_zero, add_zero, pderiv_mul,
    pderiv_eq_zero_of_notMem_vars (fun present => rightAbsent (pderiv_vars_subset left p present)),
    zero_mul, zero_add]

/-- A nonzero mixed derivative after specialization forces the linked
interaction coordinate to occur in one of the two original factors. -/
theorem paired_derivative_forces_usage [IsDomain K]
    (keep : I → Prop) (pair left right : I) (p q : MvPolynomial I K)
    (rightAbsent : right ∉ p.vars) (leftAbsent : left ∉ q.vars)
    (leftDerivative : pderiv left (zeroSpecialize keep p) ≠ 0)
    (rightDerivative : pderiv right (zeroSpecialize keep q) ≠ 0)
    (identity : zeroSpecialize keep (pderiv pair (p * q)) =
      pderiv right (pderiv left (zeroSpecialize keep (p * q)))) :
    pair ∈ p.vars ∨ pair ∈ q.vars := by
  classical
  by_contra unused
  have notP : pair ∉ p.vars := fun present => unused (Or.inl present)
  have notQ : pair ∉ q.vars := fun present => unused (Or.inr present)
  rw [pderiv_mul, pderiv_eq_zero_of_notMem_vars notP, pderiv_eq_zero_of_notMem_vars notQ,
    mul_zero, zero_mul, add_zero, map_zero, map_mul] at identity
  rw [mixed_partial_of_separate_factors left right _ _
    (fun present => rightAbsent (zeroSpecialize_vars_subset keep p present))
    (fun present => leftAbsent (zeroSpecialize_vars_subset keep q present))] at identity
  exact mul_ne_zero leftDerivative rightDerivative identity.symm

#print axioms pderiv_vars_subset
#print axioms paired_derivative_forces_usage

end CtfLean.DerivativeVariableSupport
