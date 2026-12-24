import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.BlockSelectionExpansion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-! Compare the recursive fair sign expectation with the product of the individual weights. -/
namespace CtfLean.FairSignProductMean

open BlockSelectionExpansion
open scoped BigOperators

variable {K : Type*} [Field K]

private theorem sum_bool (f : Bool → K) : ∑ b, f b = f false + f true := by
  rw [Fintype.univ_bool, Finset.sum_pair (by decide : true ≠ false), add_comm]

theorem fieldFairMean_eq_uniform_sum (n : Nat) (f : (Fin n → Bool) → K) :
    fieldFairMean f = ∑ bits : (Fin n → Bool), ((1 : K) / 2) ^ n * f bits := by
  classical
  induction n with
  | zero =>
    have : Unique (Fin 0 → Bool) := ⟨⟨Fin.elim0⟩, fun _ => funext (fun i => Fin.elim0 i)⟩
    simp only [fieldFairMean, pow_zero, one_mul, Fintype.sum_unique]
    exact congrArg f (funext fun i => Fin.elim0 i)
  | succ n ih =>
    let half : K := 1 / 2
    calc
      _ = half *
          ((∑ tail : (Fin n → Bool), half ^ n * f (Fin.cases false tail)) +
            (∑ tail : (Fin n → Bool), half ^ n * f (Fin.cases true tail))) := by
        simp only [half, fieldFairMean, ih]
      _ = ∑ pair : Bool × (Fin n → Bool), half ^ (n + 1) * f (Fin.cases pair.1 pair.2) := by
        rw [Fintype.sum_prod_type, sum_bool, mul_add]
        simp only [pow_succ', mul_assoc, Finset.mul_sum]
      _ = _ := Finset.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Bool))
        (fun _ => by simp) (fun _ _ => rfl)

theorem fieldFairMean_eq_product_weights (n : Nat) (f : (Fin n → Bool) → K) :
    fieldFairMean f = ∑ bits : (Fin n → Bool), (∏ _ : Fin n, (1 : K) / 2) * f bits := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using fieldFairMean_eq_uniform_sum n f

#print axioms fieldFairMean_eq_product_weights

end CtfLean.FairSignProductMean
