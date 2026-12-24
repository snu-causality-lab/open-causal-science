import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EvidenceTauRealization

/-! The same Evidence moment identity yields every interventional kernel
cell, including cells with a reference-valued sink. -/

namespace CtfLean.ControlledFullKernel

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization KernelRowMoments
open FiniteObservableMoments CompleteMomentLabels CompleteMomentExpansion CombinatorialCumulants
open EvidenceCumulants EvidenceMixedMoments ControlledCumulantMap ControlledTau
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]

variable (bidirected : V → V → Prop)

local notation "KeyAt" => Key (admissible := Connected bidirected) (graph := graph)
local notation "ThetaAt" => fun reference => Label (Connected bidirected) (Basis (graph := graph) reference)

theorem kernel_cell_eq_partition_moment (reference row : Valuation Value) (active : Finset V)
    (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected) [Fintype m.State]
    (theta : ThetaAt reference → ℝ)
    (centered : HasCumulants
      (centeredMoment bidirected m (fun v => UniformCenteredBasis.primal (fun _ => reference v)))
      (zeroExtend theta)) :
    kernelMass m.mechanism.toModel m.law (fun v => v ∈ active) row =
      partitionMoment (PartitionContraction.contract (AffinePartitionMoments.withConstant (zeroExtend theta))
        (rowCoefficients reference row)) active (fun _ => ()) := by
  classical
  rw [kernel_eq_joint_row_moment]
  let obs (v : V) (index : Basis (graph := graph) reference v) (state : m.State) : ℝ :=
    UniformCenteredBasis.primal (fun _ => reference v) index (responseState m.mechanism.toModel state v)
  have fits : HasCumulants (atomMoment m.law obs) (zeroExtend theta) := centered
  rw [← atomMoment_affine m.law obs (zeroExtend theta) fits
    (rowCoefficients reference row) active (fun _ => ())]
  unfold atomMoment
  apply Finset.sum_congr rfl
  intro state _
  congr 1
  apply Finset.prod_congr rfl
  intro site _
  let table := responseState m.mechanism.toModel state site.val
  calc
    _ = (indicator (row site.val) (table (rowAt (graph := graph) row site.val)) : ℝ) := by
      unfold rowIndicator indicator table rowAt responseState
      by_cases sameOutput : m.mechanism.toModel.mechanism site.val state (fun p _ => row p) = row site.val
      · simp only [ite_eq_left sameOutput]
      · simp only [ite_eq_right sameOutput]
    _ = ∑ pick : Option (Basis (graph := graph) reference site.val),
        rowCoefficients reference row site.val () pick *
          pick.elim 1 (fun idx => UniformCenteredBasis.primal (fun _ => reference site.val) idx table) :=
      by
        refine (row_indicator_affine_sum reference row site.val table).trans ?_
        apply Finset.sum_congr rfl
        intro choice _
        congr 1
        cases choice with
        | none => rfl
        | some idx =>
          simp only [Option.elim_some]
          unfold UniformCenteredBasis.primal UniformCenteredBasis.indicator
          by_cases sameTable : table = idx.val
          · simp only [ite_eq_left sameTable]
          · simp only [ite_eq_right sameTable]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro pick _
      cases pick <;> rfl

/-- A kernel at any retained subset uses only the controlled connected
coordinates of its constituent partition blocks. -/
noncomputable def kernelFromControlled (reference : Valuation Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (coords : KeyAt reference → ℝ) (active : Finset V) (row : Valuation Value) : ℝ :=
  ∑ p : Part (Connected bidirected) active, ∏ piece : ↥p.val,
    (readBlock reference different coords (pieceBlock p piece) row +
      singletonBaseline (Value := Value) (pieceBlock p piece))

theorem kernel_cell_eq_controlled_polynomials (reference row : Valuation Value) (active : Finset V)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected) [Fintype m.State]
    (theta : ThetaAt reference → ℝ)
    (centered : HasCumulants
      (centeredMoment bidirected m (fun v => UniformCenteredBasis.primal (fun _ => reference v)))
      (zeroExtend theta)) :
    kernelMass m.mechanism.toModel m.law (fun v => v ∈ active) row =
      kernelFromControlled bidirected reference different (fun j => coordinateMap reference theta j.1 j.2) active row := by
  classical
  rw [kernel_cell_eq_partition_moment bidirected reference row active m theta centered,
    contract_zeroExtend_rows reference row (singleton_connected bidirected), partitionMoment_zeroExtend]
  unfold kernelFromControlled
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.prod_congr rfl
  intro piece _
  rw [readBlock_eq_full_cumulant]
  rfl

#print axioms kernel_cell_eq_partition_moment
#print axioms kernel_cell_eq_controlled_polynomials

end CtfLean.ControlledFullKernel
