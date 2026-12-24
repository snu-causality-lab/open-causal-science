import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CompletedSCMCoordinates

/-! The unavailable-coordinate direction has finite-carrier witnesses with
strictly positive mass at every response table, and retains the original
rational denominator. -/

namespace CtfLean.CompletedRatioWitnesses

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open CompleteMomentLabels CombinatorialCumulants EvidenceCumulants EvidenceMixedMoments
open OpenControlledSCMs ControlledTau CompleteControlledCoordinates CompletedSCMCoordinates
open SourceCoordinates IntrinsicSource SourceTauCoordinates
open MvPolynomial

variable {V : Type} [Fintype V] [DecidableEq V] {Experiment : Type}
variable {Value : V → Type} {graph : Graph V} {bidirected : V → V → Prop}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]

private abbrev RealSCM (values : V → Type) (g : Graph V) (bi : V → V → Prop) :=
  RealWeights.PositiveModel.{0, 0} values g bi

local notation "SCM" => RealSCM Value graph bidirected
local notation "Coordinate" => CompleteKey (admissible := Connected bidirected) (graph := graph)

def FullResponseSupport (m : SCM) : Prop :=
  ∀ tables : ResponseState Value graph,
    0 < mass m.law (fun state => responseState m.mechanism.toModel state = tables)

theorem open_completed_coordinates_full_response_support (reference : Valuation Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v)) :
    ∃ region : Set (Coordinate reference → ℝ), IsOpen region ∧ region.Nonempty ∧
      ∀ point ∈ region, ∃ (m : SCM), Nonempty (Fintype m.State) ∧ FullResponseSupport m ∧
        modelCoordinates reference different m = point := by
  let _ : ∀ v, Nonempty (Value v) := fun v => ⟨reference v⟩
  obtain ⟨source, isOpenSource, zeroSource, realizes⟩ :=
    open_uniform_cumulants (graph := graph) bidirected symmetric at_least_two (fun v _ => reference v)
  let chart := completedHomeomorph (admissible := Connected bidirected) (graph := graph)
    reference different (singletonBaseline (Value := Value))
  refine ⟨chart '' source, chart.isOpenMap _ isOpenSource, ⟨chart 0, 0, zeroSource, rfl⟩, ?_⟩
  rintro point ⟨theta, inSource, rfl⟩
  obtain ⟨m, finite, fullSupport, realized⟩ := realizes theta inSource
  let _ := finite
  refine ⟨m, ⟨finite⟩, fullSupport, ?_⟩
  have compressedTheta : connectedCumulants bidirected reference (FiniteRealCompression.compress m) = theta := by
    funext label
    unfold connectedCumulants
    rw [centeredMoment_compress m, realized]
    simp only [zeroExtend, dite_eq_left label.1.property]
  change (chart (connectedCumulants bidirected reference (FiniteRealCompression.compress m))) = chart theta
  rw [compressedTheta]

theorem full_response_support_countermodels_of_unavailable_coordinate
    (experimentNodes : Experiment → List V) (vertices : Enumerated V)
    (reference : ReferenceValues Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v))
    (hidden : Coordinate reference.reference)
    (unavailable : ∀ cell : RealWeights.IntrinsicCell graph bidirected experimentNodes reference,
      Sum.inl (cellKey cell) ≠ hidden)
    (common numerator denominator : MvPolynomial (Coordinate reference.reference) ℝ)
    (hNumerator : numerator ≠ 0) (hOriginal : common * denominator ≠ 0)
    (coprime : IsRelPrime numerator denominator)
    (survives : hidden ∈ numerator.vars ∨ hidden ∈ denominator.vars) :
    ∃ first second : SCM,
      Nonempty (Fintype first.State) ∧ Nonempty (Fintype second.State) ∧
      FullResponseSupport first ∧ FullResponseSupport second ∧
      RealWeights.supplied experimentNodes first = RealWeights.supplied experimentNodes second ∧
      eval (modelCoordinates reference.reference different first) (common * denominator) ≠ 0 ∧
      eval (modelCoordinates reference.reference different second) (common * denominator) ≠ 0 ∧
      eval (modelCoordinates reference.reference different first) (common * numerator) /
          eval (modelCoordinates reference.reference different first) (common * denominator) ≠
        eval (modelCoordinates reference.reference different second) (common * numerator) /
          eval (modelCoordinates reference.reference different second) (common * denominator) := by
  classical
  obtain ⟨region, isOpenRegion, nonempty, realization⟩ :=
    open_completed_coordinates_full_response_support (graph := graph) reference.reference different
      symmetric at_least_two
  let definedRegion := region ∩ {point | eval point (common * denominator) ≠ 0}
  have openDefined : IsOpen definedRegion := isOpenRegion.inter
    (isClosed_singleton.isOpen_compl.preimage (MvPolynomial.continuous_eval _))
  have definedNonempty : definedRegion.Nonempty :=
    RealWeights.defined_slice_nonempty nonempty isOpenRegion hOriginal
  have hDenominator : denominator ≠ 0 := fun h => hOriginal (by rw [h, mul_zero])
  have evalDenom (point : Coordinate reference.reference → ℝ)
      (member : point ∈ definedRegion) : eval point denominator ≠ 0 :=
    fun zero => member.2 (by rw [map_mul, zero, mul_zero])
  obtain ⟨x, xIn, y, yIn, agree, contrast⟩ :=
    OpenRatio.differing_ratio_on_a_fiber hidden hNumerator hDenominator coprime survives
      definedNonempty openDefined evalDenom
  obtain ⟨first, finiteFirst, fullFirst, firstAt⟩ := realization x xIn.1
  obtain ⟨second, finiteSecond, fullSecond, secondAt⟩ := realization y yIn.1
  have inputs : RealWeights.supplied experimentNodes first = RealWeights.supplied experimentNodes second := by
    apply (RealWeights.supplied_eq_iff_intrinsic_cells_eq vertices experimentNodes reference first second).2
    funext cell
    have matchFirst := modelCoordinates_inl reference.reference different first (cellKey cell)
    have matchSecond := modelCoordinates_inl reference.reference different second (cellKey cell)
    rw [intrinsic_cell_eq_tau first, intrinsic_cell_eq_tau second, ← matchFirst, ← matchSecond, firstAt, secondAt]
    exact agree _ (unavailable cell)
  refine ⟨first, second, finiteFirst, finiteSecond, fullFirst, fullSecond, inputs, ?_, ?_, ?_⟩
  · rw [firstAt]
    exact xIn.2
  · rw [secondAt]
    exact yIn.2
  · rw [firstAt, secondAt]
    simp only [map_mul]
    have notZeroCommon (point : Coordinate reference.reference → ℝ)
        (member : point ∈ definedRegion) : eval point common ≠ 0 :=
      fun zero => member.2 (by rw [map_mul, zero, zero_mul])
    rw [CtfLean.cancel_common_factor _ _ _ (notZeroCommon x xIn),
      CtfLean.cancel_common_factor _ _ _ (notZeroCommon y yIn)]
    exact contrast

#print axioms open_completed_coordinates_full_response_support
#print axioms full_response_support_countermodels_of_unavailable_coordinate

end CtfLean.CompletedRatioWitnesses
