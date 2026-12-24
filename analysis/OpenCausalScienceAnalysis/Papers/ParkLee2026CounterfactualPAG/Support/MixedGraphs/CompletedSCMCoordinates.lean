import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.GraphSupportedCumulants
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CompletedCoordinatePolynomials
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteRealCompression
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SourceTauCoordinates

/-! Complete joint coordinates of real-weight positive SCMs, defined for
arbitrary state carriers by the finite response-law compression. -/

namespace CtfLean.CompletedSCMCoordinates

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open CompleteMomentLabels CombinatorialCumulants EvidenceMixedMoments EvidenceCumulants
open FiniteObservableIndependence GraphSupportedCumulants
open EvidenceTauRealization OpenControlledSCMs ControlledCumulantMap ControlledTau
open CompleteControlledCoordinates FiniteRealCompression
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} {graph : Graph V} {bidirected : V → V → Prop}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]

private abbrev RealSCM (values : V → Type) (g : WorldTerms.Graph V) (bi : V → V → Prop) :=
  RealWeights.PositiveModel.{0, 0} values g bi

local notation "SCM" => RealSCM Value graph bidirected
local notation "Coordinate" => CompleteKey (admissible := Connected bidirected) (graph := graph)
local notation "Baseline" => singletonBaseline (Value := Value) (admissible := Connected bidirected)

omit [DecidableEq V] [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
  [∀ v, DecidableEq (ResponseTable Value graph v)] in
theorem centeredMoment_compress {B : V → Type} (m : SCM) [Fintype m.State]
    (observable : ∀ v, B v → ResponseTable Value graph v → ℝ) :
    centeredMoment bidirected (compress m) observable = centeredMoment bidirected m observable := by
  classical
  funext active requested
  let f (tables : ResponseState Value graph) :=
    ∏ v : ↥active, observable v.val (requested v) (tables v.val)
  let values := (Finset.univ : Finset (ResponseState Value graph))
  have left := atomExpectation_fibers (compress m).law (responseState (compress m).mechanism.toModel)
    values (fun _ => Finset.mem_univ _) f
  have right := atomExpectation_fibers m.law (responseState m.mechanism.toModel)
    values (fun _ => Finset.mem_univ _) f
  change centeredMoment bidirected (compress m) observable active requested = _ at left
  change centeredMoment bidirected m observable active requested = _ at right
  rw [left, right]
  apply Finset.sum_congr rfl
  intro tables _
  exact congrArg (fun x => x * f tables)
    (congrFun (response_table_law_eq m) (fun other => other = tables))

noncomputable def modelCoordinates (reference : Valuation Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (m : SCM) : Coordinate reference → ℝ :=
  completeTau reference different Baseline (connectedCumulants bidirected reference (compress m))


private theorem finite_model_tau (reference : Valuation Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a) (m : SCM) [Fintype m.State] :
    actualTau bidirected reference m =
      jointCoordinate reference different Baseline (connectedCumulants bidirected reference m) := by
  let theta := connectedCumulants bidirected reference m
  let observable (v : V) := UniformCenteredBasis.primal (K := ℝ)
    (fun _ : ParentValues Value graph v => reference v)
  let moments : Family (Basis (graph := graph) reference) ℝ := centeredMoment bidirected m observable
  have support : cumulants moments = zeroExtend theta :=
    centered_cumulants_zeroExtend m observable
  have base : HasCumulants moments (cumulants moments) :=
    cumulants_spec (Basis := Basis (graph := graph) reference) (K := ℝ) moments
  have equations : HasCumulants moments (zeroExtend theta) :=
    Eq.mp (congrArg (HasCumulants moments) support) base
  exact actualTau_eq_joint_coordinate (graph := graph) bidirected reference different m theta equations

theorem modelCoordinates_inl (reference : Valuation Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a) (m : SCM)
    (i : Key (admissible := Connected bidirected) (graph := graph) reference) :
    modelCoordinates reference different m (Sum.inl i) = actualTau bidirected reference m i := by
  let compressed := compress m
  let theta := connectedCumulants bidirected reference compressed
  have joint : actualTau bidirected reference compressed =
      jointCoordinate reference different Baseline theta :=
    finite_model_tau reference different compressed
  have first :
      completeTau (admissible := Connected bidirected) (graph := graph) reference different Baseline theta (Sum.inl i) =
        jointCoordinate reference different Baseline theta i :=
    completeTau_inl reference different Baseline (fun B => B.property.1) theta i
  have second : actualTau bidirected reference compressed i = actualTau bidirected reference m i :=
    compressed_kernel_eq m (fun v => v ∈ i.1.val) (cornerValuation reference i.1.val i.2)
  exact first.trans ((congrFun joint i).symm.trans second)

/-- The actual completed coordinates of all compatible SCMs contain an open
region, including the vector at the uniform response-table distribution. -/
theorem open_realized_completed_coordinates (reference : Valuation Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v)) :
    ∃ region : Set (Coordinate reference → ℝ), IsOpen region ∧
      completeTau reference different Baseline
        (0 : ThetaKey (admissible := Connected bidirected) (graph := graph) reference → ℝ) ∈ region ∧
      ∀ point ∈ region, ∃ m : SCM, modelCoordinates reference different m = point := by
  let _ : ∀ v, Nonempty (Value v) := fun v => ⟨reference v⟩
  obtain ⟨source, isOpenSource, zeroSource, realizes⟩ :=
    open_uniform_cumulants (graph := graph) bidirected symmetric at_least_two (fun v _ => reference v)
  let chart := completedHomeomorph (admissible := Connected bidirected) (graph := graph)
    reference different Baseline
  refine ⟨chart '' source, chart.isOpenMap _ isOpenSource, ⟨0, zeroSource, rfl⟩, ?_⟩
  rintro point ⟨theta, inSource, rfl⟩
  obtain ⟨m, finite, _, realized⟩ := realizes theta inSource
  let _ := finite
  refine ⟨m, ?_⟩
  have compressedTheta : connectedCumulants bidirected reference (compress m) = theta := by
    funext label
    unfold connectedCumulants
    rw [centeredMoment_compress m, realized]
    simp only [zeroExtend, dite_eq_left label.1.property]
  change completeTau reference different Baseline (connectedCumulants bidirected reference (compress m)) =
    completeTau reference different Baseline theta
  rw [compressedTheta]

#print axioms centeredMoment_compress
#print axioms modelCoordinates_inl
#print axioms open_realized_completed_coordinates

end CtfLean.CompletedSCMCoordinates
