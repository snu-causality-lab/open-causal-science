import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SourceTauCoordinates

/-! Equality of the controlled row contractions is enough to give
identical observations for every supplied experiment. -/

namespace CtfLean.ControlledRowAgreement

open WorldTerms FiniteExogenous CompleteMomentLabels CombinatorialCumulants
open ControlledCumulantMap ControlledTau EvidenceCumulants EvidenceTauRealization EvidenceMixedMoments
open IntrinsicSource SourceCoordinates SourceTauCoordinates
open PartitionAffineContraction

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} {graph : Graph V} {bidirected : V → V → Prop}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]

local notation "Labels(" ref ")" => Label (Connected bidirected) (Basis (graph := graph) ref)
private abbrev RealSCM (values : V → Type) (g : Graph V) (bi : V → V → Prop) :=
  RealWeights.PositiveModel.{0, 0} values g bi

local notation "SCM" => RealSCM Value graph bidirected

omit [∀ v, DecidableEq (ResponseTable Value graph v)] in

theorem joint_coordinates_eq_of_controlled_rows_eq (reference : Valuation Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (left right : Labels(reference) → ℝ)
    (agrees : ∀ (block : Block (Connected bidirected)) (row : Valuation Value),
      blockMap reference block.val (fun i => left ⟨block, i⟩) row =
        blockMap reference block.val (fun i => right ⟨block, i⟩) row) :
    jointCoordinate reference different (singletonBaseline (Value := Value)) left =
      jointCoordinate reference different (singletonBaseline (Value := Value)) right := by
  classical
  have rowLabels (row : Valuation Value) :
      rowCumulantLabels reference row left = rowCumulantLabels reference row right := by
    funext label
    unfold rowCumulantLabels
    rw [agrees label.1 row]
  funext i
  rw [jointCoordinate_eq_partition_of_row_coefficients reference different
      (singleton_connected bidirected) left,
    jointCoordinate_eq_partition_of_row_coefficients reference different
      (singleton_connected bidirected) right,
    contract_zeroExtend_rows reference _ (singleton_connected bidirected) left,
    contract_zeroExtend_rows reference _ (singleton_connected bidirected) right,
    rowLabels]

theorem supplied_eq_of_controlled_rows_eq {Experiment : Type}
    (vertices : Enumerated V) (nodes : Experiment → List V)
    (reference : ReferenceValues Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (first second : SCM) [Fintype first.State] [Fintype second.State]
    (left right : Labels(reference.reference) → ℝ)
    (firstAt : HasCumulants
      (centeredMoment bidirected first (fun v => UniformCenteredBasis.primal (fun _ => reference.reference v)))
      (zeroExtend left))
    (secondAt : HasCumulants
      (centeredMoment bidirected second (fun v => UniformCenteredBasis.primal (fun _ => reference.reference v)))
      (zeroExtend right))
    (agrees : ∀ (block : Block (Connected bidirected)) (row : Valuation Value),
      blockMap reference.reference block.val (fun i => left ⟨block, i⟩) row =
        blockMap reference.reference block.val (fun i => right ⟨block, i⟩) row) :
    RealWeights.supplied nodes first = RealWeights.supplied nodes second := by
  have firstCells := actualTau_eq_joint_coordinate bidirected reference.reference different first left firstAt
  have secondCells := actualTau_eq_joint_coordinate bidirected reference.reference different second right secondAt
  have sameTau := firstCells.trans
    ((joint_coordinates_eq_of_controlled_rows_eq reference.reference different left right agrees).trans secondCells.symm)
  exact (supplied_eq_iff_available_tau_eq (reference := reference) vertices first second).mpr
    (fun cell => congrFun sameTau (cellKey cell))

#print axioms joint_coordinates_eq_of_controlled_rows_eq
#print axioms supplied_eq_of_controlled_rows_eq

end CtfLean.ControlledRowAgreement
