import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TriangularCoordinates
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Monoid

namespace CtfLean.TriangularCoordinates

theorem PolynomialExpr.continuous_eval {R I : Type} (coef : R → ℝ)
    (p : PolynomialExpr R I) :
    Continuous (fun x : I → ℝ => p.eval coef x) := by
  induction p with
  | constant => exact continuous_const
  | var i => exact continuous_apply i
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | sub _ _ ih₁ ih₂ => exact ih₁.sub ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂

/-- The explicit polynomial forward and inverse terms give a homeomorphism
in the product topology of the coordinate vectors. -/
def homeomorph {R I : Type} (coef : R → ℝ) (rank : I → Nat)
    (correction : Corrections R rank) : (I → ℝ) ≃ₜ (I → ℝ) where
  toFun := forward coef rank correction
  invFun := inverse coef rank correction
  left_inv := (triangular_inverse coef rank correction add_sub_cancel_right sub_add_cancel).1
  right_inv := (triangular_inverse coef rank correction add_sub_cancel_right sub_add_cancel).2
  continuous_toFun := continuous_pi (fun i => (forwardTerm rank correction i).continuous_eval coef)
  continuous_invFun := continuous_pi (fun i => (inverseTerm rank correction i).continuous_eval coef)

theorem attained_triangular_open {R I : Type} (coef : R → ℝ) (rank : I → Nat)
    (correction : Corrections R rank) (source : Set (I → ℝ))
    (openSource : IsOpen source) {base : I → ℝ} (containsBase : base ∈ source) :
    ∃ image : Set (I → ℝ), IsOpen image ∧ forward coef rank correction base ∈ image ∧
      ∀ y ∈ image, ∃ x ∈ source, forward coef rank correction x = y := by
  refine ⟨forward coef rank correction '' source, ?_, ⟨base, containsBase, rfl⟩, ?_⟩
  · exact (homeomorph coef rank correction).isOpenMap source openSource
  · intro y attained
    exact attained

#print axioms homeomorph
#print axioms attained_triangular_open

end CtfLean.TriangularCoordinates
