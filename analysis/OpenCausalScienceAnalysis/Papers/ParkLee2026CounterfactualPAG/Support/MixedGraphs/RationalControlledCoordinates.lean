import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RationalWitnessWeights
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ControlledRowCumulants

/-! Exact rational lifts for the controlled corner arrays and the
triangular inversion from joint kernel cells. -/

namespace CtfLean.ControlledTau

open WorldTerms FiniteExogenous CompleteMomentLabels ControlledCumulantMap
open TriangularCoordinates RationalWitnessWeights
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} {graph : Graph V} {admissible : Finset V → Prop}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (Value v)] [∀ v, Fintype (ResponseTable Value graph v)] in
private theorem cast_rowCoefficient (reference : Valuation Value) (x : Valuation Value)
    (v : V) (b : Basis (graph := graph) reference v) :
    ((rowCoefficient (K := ℚ) (reference v) (rowAt (graph := graph) x v) (x v) b : ℚ) : ℝ) =
      rowCoefficient (K := ℝ) (reference v) (rowAt (graph := graph) x v) (x v) b := by
  unfold rowCoefficient indicator
  by_cases seen : b.val (rowAt (graph := graph) x v) = x v <;>
    by_cases base : reference v = x v <;> simp [seen, base]

theorem blockMap_cast (reference : Valuation Value) (C : Finset V)
    (parameters : ((v : ↥C) → Basis (graph := graph) reference v.val) → ℚ) (x : Valuation Value) :
    ((blockMap reference C parameters x : ℚ) : ℝ) =
      blockMap reference C (fun i => (parameters i : ℝ)) x := by
  classical
  unfold blockMap
  change Rat.castHom ℝ _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  exact cast_rowCoefficient reference x v.val (i v)

set_option maxHeartbeats 600000 in
theorem rational_controlled_corners (reference : Valuation Value)
    (different : ∀ v, ∀ a : Value v, ∃ b, b ≠ a)
    (array : Key (admissible := admissible) (graph := graph) reference → ℚ) :
    ∃ theta : Label admissible (Basis (graph := graph) reference) → ℚ,
      ∀ i, coordinateMap reference (fun label => (theta label : ℝ)) i.1 i.2 = (array i : ℝ) := by
  let theta : Label admissible (Basis (graph := graph) reference) → ℚ :=
    coordinateLift (K := ℚ) reference different (fun B corner => array ⟨B, corner⟩)
  refine ⟨theta, ?_⟩
  intro i
  let q := fun j => theta ⟨i.1, j⟩
  let row := cornerValuation reference i.1.val i.2
  change blockMap reference i.1.val (fun j => (q j : ℝ)) row = (array i : ℝ)
  rw [← blockMap_cast reference i.1.val q row]
  exact congrArg (fun q : ℚ => (q : ℝ)) (block_right_inverse (K := ℚ) reference different i.1.val
    (fun corner => array ⟨i.1, corner⟩) i.2)

private theorem readBlock_isRational (reference : Valuation Value)
    (different : ∀ v, ∀ a : Value v, ∃ b, b ≠ a)
    (controlled : Key (admissible := admissible) (graph := graph) reference → ℝ)
    (rational : ∀ i, IsRational (controlled i)) (B : Block admissible) (x : Valuation Value) :
    IsRational (readBlock reference different controlled B x) := by
  choose q q_spec using rational
  let first := readBlock reference different controlled B
  let lift := blockLift reference different B.val (fun corner => q ⟨B, corner⟩)
  let second := blockMap reference B.val (fun i => (lift i : ℝ))
  have onCorner (corner : Corner (graph := graph) reference B.val) :
      first (cornerValuation reference B.val corner) = second (cornerValuation reference B.val corner) := by
    unfold first readBlock second
    rw [block_right_inverse, ← blockMap_cast]
    exact (q_spec ⟨B, corner⟩).symm.trans ((congrArg (fun r : ℚ => (r : ℝ))
      (block_right_inverse (K := ℚ) reference different B.val (fun c => q ⟨B, c⟩) corner)).symm)
  have same : first = second := by
    apply corner_determines_grid reference B.val first second
    · exact blockMap_isContextual _ _ _
    · exact blockMap_isContextual _ _ _
    · exact blockMap_zeroOnSinks _ _ _
    · exact blockMap_zeroOnSinks _ _ _
    · exact onCorner
  change IsRational (first x)
  rw [same]
  exact ⟨blockMap reference B.val lift x, blockMap_cast reference B.val lift x⟩

theorem rowMoment_isRational (reference : Valuation Value)
    (different : ∀ v, ∀ a : Value v, ∃ b, b ≠ a)
    (baseline : Block admissible → ℝ) (baselineRational : ∀ block, IsRational (baseline block))
    (controlled : Key (admissible := admissible) (graph := graph) reference → ℝ)
    (rational : ∀ i, IsRational (controlled i)) (B : Block admissible) (x : Valuation Value) :
    IsRational (rowMoment reference different baseline controlled B x) := by
  classical
  unfold rowMoment
  exact finset_sum_isRational _ _ (fun partition _ =>
    finset_prod_isRational _ _ (fun piece _ =>
      (readBlock_isRational reference different controlled rational (pieceBlock partition piece) x).add
        (baselineRational _)))

private theorem correction_eval_isRational (reference : Valuation Value)
    (different : ∀ v, ∀ a : Value v, ∃ b, b ≠ a)
    (baseline : Block admissible → ℝ) (baselineRational : ∀ block, IsRational (baseline block))
    (nonempty : ∀ block : Block admissible, block.val.Nonempty)
    (i : Key (admissible := admissible) (graph := graph) reference)
    (smaller : Lower (rank reference) i → ℝ) (rational : ∀ j, IsRational (smaller j)) :
    IsRational ((correction reference different baseline i).eval id smaller) := by
  classical
  let full (j : Key (admissible := admissible) (graph := graph) reference) : ℝ :=
    if less : rank reference j < rank reference i then smaller ⟨j, less⟩ else 0
  have fullRational (j : Key (admissible := admissible) (graph := graph) reference) : IsRational (full j) := by
    unfold full
    split
    · exact rational _
    · exact isRational_zero
  have valid := rowMoment_isRational reference different baseline baselineRational full fullRational i.1
    (cornerValuation reference i.1.val i.2)
  have evaluated := congrFun (rowMoment_eq_triangular reference different baseline nonempty full) i
  have below : (fun j : Lower (rank reference) i => full j.val) = smaller := by
    funext j
    exact dite_eq_left j.property
  have zero : full i = 0 := dite_eq_right (lt_irrefl _)
  rw [evaluated, forward_at, zero, zero_add, below] at valid
  exact valid

/-- Inverting the same triangular source map at rational joint cells
gives rational controlled cumulants. -/
theorem inverse_joint_cells_isRational (reference : Valuation Value)
    (different : ∀ v, ∀ a : Value v, ∃ b, b ≠ a)
    (baseline : Block admissible → ℝ) (baselineRational : ∀ block, IsRational (baseline block))
    (nonempty : ∀ block : Block admissible, block.val.Nonempty)
    (cells : Key (admissible := admissible) (graph := graph) reference → ℝ)
    (rational : ∀ j, IsRational (cells j))
    (i : Key (admissible := admissible) (graph := graph) reference) :
    IsRational (inverse id (rank reference) (correction reference different baseline) cells i) := by
  rw [inverse_at]
  apply (rational i).sub
  apply correction_eval_isRational reference different baseline baselineRational nonempty
  intro j
  exact inverse_joint_cells_isRational reference different baseline baselineRational nonempty cells rational j.val
termination_by rank reference i
decreasing_by exact j.property

#print axioms rational_controlled_corners
#print axioms inverse_joint_cells_isRational

end CtfLean.ControlledTau
