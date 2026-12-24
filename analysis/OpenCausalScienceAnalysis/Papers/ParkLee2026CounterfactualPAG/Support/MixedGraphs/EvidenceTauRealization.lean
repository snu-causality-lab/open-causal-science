import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteObservableMoments
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ControlledRowCumulants
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.OpenControlledSCMs

/-! The triangular coordinate map gives the actual joint kernel cells of
the realizing SCMs. Its image contains an open neighborhood. -/

namespace CtfLean.EvidenceTauRealization

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization KernelRowMoments
open FiniteObservableMoments CompleteMomentLabels CombinatorialCumulants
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

/-- These coordinates are ordinary kernel cells, using any completion of
a nonreference sink corner and its tail context to a full row. -/
noncomputable def actualTau (reference : Valuation Value)
    (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected) (i : KeyAt reference) : ℝ :=
  kernelMass m.mechanism.toModel m.law (fun v => v ∈ i.1.val)
    (cornerValuation reference i.1.val i.2)

theorem actualTau_eq_joint_coordinate (reference : Valuation Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected) [Fintype m.State]
    (theta : ThetaAt reference → ℝ)
    (centered : HasCumulants
      (centeredMoment bidirected m (fun v => UniformCenteredBasis.primal (fun _ => reference v)))
      (zeroExtend theta)) :
    actualTau bidirected reference m =
      jointCoordinate reference different (singletonBaseline (Value := Value)) theta := by
  classical
  funext i
  rw [actualTau, kernel_eq_joint_row_moment,
    jointCoordinate_eq_partition_of_row_coefficients reference different (singleton_connected bidirected)]
  let row := cornerValuation reference i.1.val i.2
  let obs (v : V) (index : Basis (graph := graph) reference v) (state : m.State) : ℝ :=
    UniformCenteredBasis.primal (fun _ => reference v) index (responseState m.mechanism.toModel state v)
  have fits : HasCumulants (atomMoment m.law obs) (zeroExtend theta) := centered
  rw [← atomMoment_affine m.law obs (zeroExtend theta) fits
    (rowCoefficients reference row) i.1.val (fun _ => ())]
  unfold atomMoment
  apply Finset.sum_congr rfl
  intro state _
  congr 1
  apply Finset.prod_congr rfl
  intro site _
  change rowIndicator m.mechanism.toModel row site.val state = _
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

/-- There is an open set of actual joint kernel cells around the joint-cell
vector at zero centered cumulants, with full response support throughout. -/
theorem attainable_open_actual_tau (reference : Valuation Value)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v))
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a) :
    ∃ region : Set (KeyAt reference → ℝ), IsOpen region ∧
      jointCoordinate reference different (singletonBaseline (Value := Value)) (0 : ThetaAt reference → ℝ) ∈ region ∧
      ∀ tau ∈ region, ∃ (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected),
        actualTau bidirected reference m = tau ∧
        ∀ tables : ResponseState Value graph,
          0 < mass m.law (fun point => responseState m.mechanism.toModel point = tables) := by
  let _ : ∀ v, Nonempty (Value v) := fun v => ⟨reference v⟩
  obtain ⟨source, isOpenSource, zeroInSource, realizeSource⟩ :=
    open_uniform_cumulants (graph := graph) bidirected symmetric at_least_two (fun v _ => reference v)
  let map := jointCoordinate (admissible := Connected bidirected) (graph := graph) reference different
    (singletonBaseline (Value := Value))
  have isOpenMap : IsOpenMap map :=
    jointCoordinate_isOpenMap reference different (singletonBaseline (Value := Value)) (fun B => B.property.1)
  refine ⟨map '' source, isOpenMap source isOpenSource, ⟨0, zeroInSource, rfl⟩, ?_⟩
  rintro tau ⟨theta, inSource, rfl⟩
  obtain ⟨m, finite, fullSupport, realized⟩ := realizeSource theta inSource
  let _ := finite
  have centered := cumulants_spec
    (centeredMoment bidirected m (fun v => UniformCenteredBasis.primal (fun _ => reference v)))
  rw [realized] at centered
  exact ⟨m, actualTau_eq_joint_coordinate bidirected reference different m theta centered, fullSupport⟩

#print axioms actualTau_eq_joint_coordinate
#print axioms attainable_open_actual_tau

end CtfLean.EvidenceTauRealization
