import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SelectedRowPerturbation

/-! Insert the row perturbation at one connected block in the indexed
cumulant family. -/

namespace CtfLean.RankedBlockCumulants

open WorldTerms FiniteExogenous CompleteMomentLabels ControlledCumulantMap ControlledTau
open CombinatorialCumulants PartitionAffineContraction AffinePartitionMoments
open scoped BigOperators
open Classical

variable {V : Type} {Value : V → Type} {graph : Graph V}
variable {admissible : Finset V → Prop}
variable (reference : Valuation Value)

noncomputable def putBlock (changed : Block admissible)
    (values : ((v : ↥changed.val) → Basis (graph := graph) reference v.val) → ℝ) :
    Label admissible (Basis (graph := graph) reference) → ℝ
  | ⟨block, i⟩ =>
    if same : block = changed then values (cast (congrArg
      (fun b : Block admissible => (v : ↥b.val) → Basis (graph := graph) reference v.val) same) i)
    else 0

@[simp]
theorem putBlock_at (changed : Block admissible)
    (values : ((v : ↥changed.val) → Basis (graph := graph) reference v.val) → ℝ)
    (i : (v : ↥changed.val) → Basis (graph := graph) reference v.val) :
    putBlock reference changed values ⟨changed, i⟩ = values i := by
  simp [putBlock]

theorem putBlock_away (changed block : Block admissible) (other : block ≠ changed)
    (values : ((v : ↥changed.val) → Basis (graph := graph) reference v.val) → ℝ)
    (i : (v : ↥block.val) → Basis (graph := graph) reference v.val) :
    putBlock reference changed values ⟨block, i⟩ = 0 := by
  simp [putBlock, other]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]

set_option maxHeartbeats 250000 in
theorem blockMap_rankOne (block : Finset V)
    (rows : (v : ↥block) → Row (graph := graph) (Value := Value) v.val)
    (plus minus : (v : ↥block) → Value v.val) (full : Valuation Value) (size : ℝ) :
    blockMap (K := ℝ) (graph := graph) reference block
        (SelectedRowPerturbation.rankOne reference block rows plus minus size) full =
      SelectedRowPerturbation.contract reference block rows plus minus
        (fun v => rowAt (graph := graph) full v.val) (fun v => full v.val) size := by
  classical
  unfold blockMap SelectedRowPerturbation.contract
  refine Finset.sum_congr ?_ ?_
  · ext x
    simp
  · intro i _
    congr 1

end CtfLean.RankedBlockCumulants
