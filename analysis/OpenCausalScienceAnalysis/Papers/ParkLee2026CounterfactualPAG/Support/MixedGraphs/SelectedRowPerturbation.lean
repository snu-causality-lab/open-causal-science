import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ControlledRowCumulants
import Mathlib.Basic.Real.Basic

/-! The contraction of a rank-one cumulant perturbation with row
indicators. Unlike an ordinary-kernel row, selected contexts may give
different inputs to different mechanisms for one parent variable. -/

namespace CtfLean.SelectedRowPerturbation

open WorldTerms FiniteExogenous ControlledCumulantMap
open scoped BigOperators
open Classical


variable {V : Type} [DecidableEq V] {Value : V → Type} {graph : Graph V}
variable [∀ v, DecidableEq (Value v)] [∀ v, Fintype (ResponseTable Value graph v)]
variable (reference : Valuation Value) (block : Finset V)
variable (rows : (v : ↥block) → Row (graph := graph) (Value := Value) v.val)
variable (plus minus : (v : ↥block) → Value v.val)

noncomputable def rankOne (size : ℝ) (index : (v : ↥block) → Basis (graph := graph) reference v.val) :
    ℝ := by
  classical
  exact size * ∏ v : ↥block, localLift (reference v.val) (rows v) (plus v) (minus v) (index v)

noncomputable def contract
    (incoming : (v : ↥block) → Row (graph := graph) (Value := Value) v.val)
    (outgoing : (v : ↥block) → Value v.val) (size : ℝ) : ℝ := by
  classical
  exact ∑ index, rankOne reference block rows plus minus size index *
    ∏ v : ↥block, rowCoefficient (reference v.val) (incoming v) (outgoing v) (index v)

set_option maxHeartbeats 800000 in
theorem contract_eq_guards
    (incoming : (v : ↥block) → Row (graph := graph) (Value := Value) v.val)
    (outgoing : (v : ↥block) → Value v.val) (size : ℝ) :
    contract reference block rows plus minus incoming outgoing size =
      size * ∏ v : ↥block, (if incoming v = rows v then
        indicator (outgoing v) (plus v) - indicator (outgoing v) (minus v) else 0 : ℝ) := by
  classical
  unfold contract rankOne
  calc
    _ = size * ∑ index : (v : ↥block) → Basis (graph := graph) reference v.val,
        ∏ v : ↥block, rowCoefficient (reference v.val) (incoming v) (outgoing v) (index v) *
          localLift (reference v.val) (rows v) (plus v) (minus v) (index v) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro index _
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      exact congrArg (size * ·) (Finset.prod_congr rfl (fun _ _ => mul_comm _ _))
    _ = _ := by
      congr 1
      let f (v : ↥block) (i : Basis (graph := graph) reference v.val) : ℝ :=
        rowCoefficient (reference v.val) (incoming v) (outgoing v) i *
          localLift (reference v.val) (rows v) (plus v) (minus v) i
      change (∑ index : (v : ↥block) → Basis (graph := graph) reference v.val, ∏ v, f v (index v)) = _
      calc
        _ = ∏ v : ↥block, ∑ i, f v i := (Fintype.prod_sum f).symm
        _ = _ := by
          apply Finset.prod_congr rfl
          intro v _
          exact eval_localLift (reference v.val) (incoming v) (rows v) (outgoing v) (plus v) (minus v)

theorem contract_at_selected (different : ∀ v, minus v ≠ plus v) (size : ℝ) :
    contract reference block rows plus minus rows plus size = size := by
  classical
  rw [contract_eq_guards]
  simp [indicator, different]

#print axioms contract_eq_guards
#print axioms contract_at_selected

end CtfLean.SelectedRowPerturbation
