import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RelabelTableLaw

/-! A selection-table event imposing one condition on each independent cell
has the product of its one-cell probabilities. -/

namespace CtfLean.RelabelTableLaw

open DomainExtension FiniteExogenous KernelSemantics KernelFactorization FiniteProductLaw
open scoped BigOperators

variable {Var : Type*} {Old New : Var → Type*} {K : Type}
variable [Fintype Var] [∀ x, Fintype (Old x)] [∀ x, Fintype (New x)]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem ofMarginals_cylinder (extension : Extension Old New)
    (weight : (cell : TableCell Old) → Fiber extension cell → K)
    (nonnegative : ∀ cell a, 0 ≤ weight cell a)
    (normalized : ∀ cell, ∑ a, weight cell a = 1)
    (allowed : (cell : TableCell Old) → Fiber extension cell → Prop) :
    mass (ofMarginals extension weight nonnegative normalized)
        (fun selection => ∀ cell, allowed cell ((tableEquiv extension).symm selection cell)) =
      (by classical exact ∏ cell, ∑ a, if allowed cell a then weight cell a else 0) := by
  classical
  rw [ofMarginals_mass]
  simp only [pushforward, Equiv.symm_apply_apply, finiteMass]
  rw [Fintype.prod_sum (fun cell a => if allowed cell a then weight cell a else 0)]
  apply Finset.sum_congr rfl
  intro entries _
  by_cases all : ∀ cell, allowed cell (entries cell)
  · simp only [ite_eq_left all, productWeight]
    exact Finset.prod_congr rfl (fun cell _ => (ite_eq_left (all cell)).symm)
  · rw [ite_eq_right all]
    obtain ⟨cell, rejected⟩ := not_forall.mp all
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ cell)
    exact ite_eq_right rejected

/-- Fix each selected cell to one specified entry; unselected cells contribute
unit mass. The predicate counts each old variable-value pair once. -/
theorem ofMarginals_fixed_cells (extension : Extension Old New)
    (weight : (cell : TableCell Old) → Fiber extension cell → K)
    (nonnegative : ∀ cell a, 0 ≤ weight cell a)
    (normalized : ∀ cell, ∑ a, weight cell a = 1)
    (target : Selection extension) (fixed : TableCell Old → Prop) :
    mass (ofMarginals extension weight nonnegative normalized)
        (fun selection => ∀ cell, fixed cell →
          (tableEquiv extension).symm selection cell = (tableEquiv extension).symm target cell) =
      (by
        classical
        exact ∏ cell ∈ Finset.univ.filter fixed, weight cell ((tableEquiv extension).symm target cell)) := by
  classical
  let targetEntry := (tableEquiv extension).symm target
  have h := ofMarginals_cylinder extension weight nonnegative normalized
    (fun cell entry => fixed cell → entry = targetEntry cell)
  rw [h, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro cell _
  by_cases kept : fixed cell
  · rw [ite_eq_left kept]
    simp only [kept, true_implies, Finset.sum_ite_eq', Finset.mem_univ, ite_true, targetEntry]
  · simp [kept, normalized cell]

theorem uniformLaw_fixed_cells (extension : Extension Old New)
    (target : Selection extension) (fixed : TableCell Old → Prop) :
    mass (uniformLaw extension : FiniteLaw _ K)
        (fun selection => ∀ cell, fixed cell →
          (tableEquiv extension).symm selection cell = (tableEquiv extension).symm target cell) =
      (by
        classical
        exact ∏ cell ∈ Finset.univ.filter fixed,
          (uniform extension cell ((tableEquiv extension).symm target cell) : K)) :=
  ofMarginals_fixed_cells extension (uniform extension) _ _ target fixed

#print axioms ofMarginals_fixed_cells

end CtfLean.RelabelTableLaw
