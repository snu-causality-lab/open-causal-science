import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RankedBlockCumulants
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PerNodeRowMoments
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SingleBlockMoment

/-! Contract the perturbation using the selected, per-mechanism rows. -/

namespace CtfLean.SelectedShiftedMoment

open WorldTerms FiniteExogenous CompleteMomentLabels ControlledCumulantMap ControlledTau
open CombinatorialCumulants PartitionAffineContraction AffinePartitionMoments
open PerNodeRowMoments RankedBlockCumulants SingleBlockMoment
open Classical
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable {admissible : Finset V → Prop}

noncomputable def shift (reference : Valuation Value) (changed : Block admissible)
    (profiles : V → Valuation Value) (errors : Valuation Value) (size : ℝ) :
    Label admissible (Basis (graph := graph) reference) → ℝ :=
  putBlock reference changed (SelectedRowPerturbation.rankOne reference changed.val
    (fun v => rowAt (graph := graph) (profiles v.val) v.val)
    (fun v => profiles v.val v.val) (fun v => errors v.val) size)

set_option maxHeartbeats 500000 in
/-- The selected contraction is precisely a shift of one joint cumulant
away from the independent uniform row baselines. -/
theorem contract_selected_eq_shifted (reference : Valuation Value) (changed : Block admissible)
    (profiles : V → Valuation Value) (errors : Valuation Value)
    (different : ∀ v ∈ changed.val, errors v ≠ profiles v v) (size : ℝ) :
    PartitionContraction.contract
      (withConstant (zeroExtend (shift (graph := graph) reference changed profiles errors size)))
      (coefficients (graph := graph) reference profiles) =
      shifted (fun v => 1 / (Fintype.card (Value v) : ℝ)) changed.val size := by
  classical
  funext block requested
  rw [contract_withConstant]
  let theta := shift (graph := graph) reference changed profiles errors size
  have centered :
      PartitionContraction.contract (zeroExtend theta)
        (fun v b i => coefficients (graph := graph) reference profiles v b (some i)) block requested =
        if block = changed.val then size else 0 := by
    by_cases same : block = changed.val
    · subst block
      rw [ite_eq_left rfl]
      let rows := fun v : ↥changed.val => rowAt (graph := graph) (profiles v.val) v.val
      let plus := fun v : ↥changed.val => profiles v.val v.val
      let minus := fun v : ↥changed.val => errors v.val
      have atRows := SelectedRowPerturbation.contract_at_selected reference changed.val rows plus minus
        (fun v => different v.val v.property) size
      have point (i : (v : ↥changed.val) → Basis (graph := graph) reference v.val) :
          zeroExtend theta changed.val i =
            SelectedRowPerturbation.rankOne reference changed.val rows plus minus size i := by
        simp only [zeroExtend, dite_eq_left changed.property, theta, shift, putBlock_at, rows, plus, minus]
      calc
        _ = SelectedRowPerturbation.contract reference changed.val rows plus minus rows plus size := by
          unfold PartitionContraction.contract SelectedRowPerturbation.contract
          refine Finset.sum_congr ?_ ?_
          · ext i
            simp
          · intro i _
            rw [point]
            congr 1
        _ = size := atRows
    · rw [ite_eq_right same]
      have point (i : (v : ↥block) → Basis (graph := graph) reference v.val) :
          zeroExtend theta block i = 0 := by
        by_cases allowed : admissible block
        · have other : (⟨block, allowed⟩ : Block admissible) ≠ changed :=
            fun equal => same (congrArg Subtype.val equal)
          simp only [zeroExtend, dite_eq_left allowed, theta, shift, putBlock_away _ _ _ other]
        · exact dite_eq_right allowed
      unfold PartitionContraction.contract
      simp only [point, zero_mul, Finset.sum_const_zero]
  rw [centered]
  unfold shifted baseline
  rw [add_comm]
  rfl

#print axioms contract_selected_eq_shifted

end CtfLean.SelectedShiftedMoment
