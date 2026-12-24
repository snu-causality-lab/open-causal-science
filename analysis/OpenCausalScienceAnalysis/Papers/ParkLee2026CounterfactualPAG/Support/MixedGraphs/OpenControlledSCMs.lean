import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EvidenceCumulants
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ControlledCumulantOpen

/-! The open set of realized SCM cumulants projects to an open set of
controlled coordinates as defined by the linear response-basis map. -/

namespace CtfLean.OpenControlledSCMs

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open CompleteMomentLabels CombinatorialCumulants EvidenceCumulants EvidenceMixedMoments
open ControlledCumulantMap

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]
variable (bidirected : V → V → Prop)

local notation "ConnectedBlock" => Block (Connected bidirected)

/-- Extract the entries of the SCM cumulant family indexed by connected blocks. -/
noncomputable def connectedCumulants (reference : Valuation Value)
    (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected) [Fintype m.State] :
    Label (Connected bidirected) (Basis (graph := graph) reference) → ℝ :=
  fun label =>
    cumulants (centeredMoment bidirected m (fun v => UniformCenteredBasis.primal (fun _ => reference v)))
      label.1.val label.2

omit [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)] in
private theorem connected_cumulants_of_realization (reference : Valuation Value)
    (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected) [Fintype m.State]
    (theta : Label (Connected bidirected) (Basis (graph := graph) reference) → ℝ)
    (realization : cumulants (centeredMoment bidirected m (fun v =>
      UniformCenteredBasis.primal (fun _ => reference v))) = zeroExtend theta) :
    connectedCumulants bidirected reference m = theta := by
  funext label
  unfold connectedCumulants
  rw [realization]
  simp only [zeroExtend, dite_eq_left label.1.property]

theorem attainable_open_controlled_coordinates (reference : Valuation Value)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v)) :
    ∃ openRegion : Set ((B : ConnectedBlock) → Corner (graph := graph) reference B.val → ℝ),
      IsOpen openRegion ∧ 0 ∈ openRegion ∧
      ∀ kappa ∈ openRegion, ∃ (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected)
        (finite : Fintype m.State),
        (∀ tables : ResponseState Value graph,
          0 < mass m.law (fun point => responseState m.mechanism.toModel point = tables)) ∧
        letI := finite
        coordinateMap reference (connectedCumulants bidirected reference m) = kappa := by
  let _ : ∀ v, Nonempty (Value v) := fun v => ⟨reference v⟩
  have different (v : V) (a : Value v) : ∃ b : Value v, b ≠ a :=
    Nonempty.elim (UniformCenteredBasis.index_nonempty a (at_least_two v)) (fun b => ⟨b.val, b.property⟩)
  obtain ⟨neighborhood, isOpenNeighborhood, containsZero, realizes⟩ :=
    open_uniform_cumulants (graph := graph) bidirected symmetric at_least_two (fun v _ => reference v)
  obtain ⟨openRegion, isOpenRegion, zeroInRegion, lifts⟩ :=
    attainable_open_corner_coordinates reference different neighborhood isOpenNeighborhood containsZero
  refine ⟨openRegion, isOpenRegion, zeroInRegion, ?_⟩
  intro kappa inRegion
  obtain ⟨theta, inNeighborhood, mapTheta⟩ := lifts kappa inRegion
  obtain ⟨m, finite, fullSupport, realization⟩ := realizes theta inNeighborhood
  let _ := finite
  exact ⟨m, finite, fullSupport,
    (connected_cumulants_of_realization bidirected reference m theta realization).symm ▸ mapTheta⟩

omit [∀ v, DecidableEq (Value v)] in
/-- The positive SCMs with full response support separate real polynomials
in the connected cumulants. -/
theorem polynomial_detected_by_positive_scms (reference : Valuation Value)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v))
    (polynomial : MvPolynomial (Label (Connected bidirected) (Basis (graph := graph) reference)) ℝ)
    (nonzero : polynomial ≠ 0) :
    ∃ (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected) (finite : Fintype m.State),
      (∀ tables : ResponseState Value graph,
        0 < mass m.law (fun point => responseState m.mechanism.toModel point = tables)) ∧
      letI := finite
      MvPolynomial.eval (connectedCumulants bidirected reference m) polynomial ≠ 0 := by
  let _ : ∀ v, Nonempty (Value v) := fun v => ⟨reference v⟩
  obtain ⟨region, openRegion, containsZero, realizes⟩ :=
    open_uniform_cumulants (graph := graph) bidirected symmetric at_least_two (fun v _ => reference v)
  have distinguishes : ∃ theta ∈ region, MvPolynomial.eval theta polynomial ≠ 0 := by
    by_contra none
    apply nonzero
    apply OpenRatio.polynomials_eq_of_eval_eq_on_open ⟨0, containsZero⟩ openRegion
    intro theta present
    by_contra different
    exact none ⟨theta, present, fun zero => different (zero.trans (map_zero (MvPolynomial.eval theta)).symm)⟩
  obtain ⟨theta, present, detected⟩ := distinguishes
  obtain ⟨m, finite, fullSupport, realization⟩ := realizes theta present
  let _ := finite
  have same := connected_cumulants_of_realization bidirected reference m theta realization
  exact ⟨m, finite, fullSupport, same.symm ▸ detected⟩

#print axioms attainable_open_controlled_coordinates
#print axioms polynomial_detected_by_positive_scms

end CtfLean.OpenControlledSCMs
