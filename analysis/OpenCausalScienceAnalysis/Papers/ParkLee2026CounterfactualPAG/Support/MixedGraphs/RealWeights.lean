import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.IntrinsicSource
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.UnconditionalSuccess
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.OpenRatio
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Topology.Algebra.MvPolynomial

/-! Real-weight specialization and the interface from Evidence's source
coordinates to its open-set necessity proof. -/

namespace CtfLean.RealWeights

open WorldTerms KernelSemantics KernelFactorization FiniteExogenous
open SourceCoordinates IntrinsicSource

universe v w
variable {Var : Type} {Value : Var → Type v} {graph : Graph Var}
variable {bidirected : Var → Var → Prop} {Experiment : Type}

/-- A finite real-weight SCM with observational positivity and the manuscript's
block independence condition. Its state space can vary across models. -/
structure PositiveModel (Value : Var → Type v) (graph : Graph Var)
    (bidirected : Var → Var → Prop) where
  State : Type w
  mechanism : LocalModel.{0, v, w, w} Value State graph
  law : FiniteLaw State ℝ
  independent : TermDAGEvaluation.Compatible mechanism law bidirected
  positive : ∀ row, observedMass mechanism.toModel law row > 0

noncomputable def supplied (experimentNodes : Experiment → List Var)
    (model : PositiveModel.{v, w} Value graph bidirected) :
    Experiment → Valuation Value → ℝ :=
  fun q row => kernelMass model.mechanism.toModel model.law (fun x => x ∈ experimentNodes q) row

/-- Full rows represent the corner cells. Changing an irrelevant fixed input
does not change the kernel cell, by kernel invariance. -/
structure IntrinsicCell (graph : Graph Var) (bidirected : Var → Var → Prop)
    (experimentNodes : Experiment → List Var) (reference : ReferenceValues Value) where
  retained : Var → Prop
  intrinsic : IsSuppliedIntrinsic graph bidirected experimentNodes retained
  row : Valuation Value
  nonreference : ∀ sink, SinkKernels.IsSink graph retained sink → row sink ≠ reference.reference sink

noncomputable def intrinsicCells {experimentNodes : Experiment → List Var} {reference : ReferenceValues Value}
    (model : PositiveModel.{v, w} Value graph bidirected) :
    IntrinsicCell graph bidirected experimentNodes reference → ℝ :=
  fun cell => kernelMass model.mechanism.toModel model.law cell.retained cell.row

theorem supplied_eq_iff_intrinsic_cells_eq (vertices : Enumerated Var)
    (experimentNodes : Experiment → List Var) (reference : ReferenceValues Value)
    (first second : PositiveModel.{v, w} Value graph bidirected) :
    supplied experimentNodes first = supplied experimentNodes second ↔
      intrinsicCells (reference := reference) (experimentNodes := experimentNodes) first =
        intrinsicCells second := by
  have equality := supplied_kernels_eq_iff_intrinsic_cells experimentNodes vertices reference
    first.mechanism second.mechanism first.law second.law
    first.independent second.independent first.positive second.positive
  constructor
  · intro sameSource
    funext cell
    exact equality.mp (fun q row => congrFun (congrFun sameSource q) row)
      cell.retained cell.intrinsic cell.row cell.nonreference
  · intro sameCells
    funext q row
    exact equality.mpr (fun retained intrinsic row nonreference =>
      congrFun sameCells ⟨retained, intrinsic, row, nonreference⟩) q row

/-- A surviving hidden coordinate gives a real SCM counterpair once the
defined region is realized with the indicated intrinsic cells. -/
theorem countermodels_of_open_intrinsic_realization
    {Coordinates : Type} [Finite Coordinates]
    (experimentNodes : Experiment → List Var) (vertices : Enumerated Var)
    (reference : ReferenceValues Value)
    (coordinateOfCell : IntrinsicCell graph bidirected experimentNodes reference → Coordinates)
    (hidden : Coordinates) (notASource : ∀ cell, coordinateOfCell cell ≠ hidden)
    {numerator denominator : MvPolynomial Coordinates ℝ}
    (hNumerator : numerator ≠ 0) (hDenominator : denominator ≠ 0)
    (hCoprime : IsRelPrime numerator denominator)
    (survives : hidden ∈ numerator.vars ∨ hidden ∈ denominator.vars)
    {region : Set (Coordinates → ℝ)} (nonempty : region.Nonempty) (isOpen : IsOpen region)
    (denominatorNonzero : ∀ point ∈ region, MvPolynomial.eval point denominator ≠ 0)
    (defined : PositiveModel.{v, w} Value graph bidirected → Prop)
    (target : PositiveModel.{v, w} Value graph bidirected → ℝ)
    (realization : ∀ point ∈ region, ∃ model, defined model ∧
      intrinsicCells model = (fun cell => point (coordinateOfCell cell)) ∧
      target model = MvPolynomial.eval point numerator / MvPolynomial.eval point denominator) :
    ∃ first second, defined first ∧ defined second ∧
      supplied experimentNodes first = supplied experimentNodes second ∧ target first ≠ target second := by
  obtain ⟨first, second, firstDefined, secondDefined, sameCells, contrast⟩ :=
    OpenRatio.model_counterpair_of_surviving_coordinate hidden hNumerator hDenominator hCoprime
      survives nonempty isOpen denominatorNonzero defined intrinsicCells target
      (fun point cell => point (coordinateOfCell cell))
      (fun left _ right _ same => funext (fun cell => same (coordinateOfCell cell) (notASource cell)))
      realization
  exact ⟨first, second, firstDefined, secondDefined,
    (supplied_eq_iff_intrinsic_cells_eq vertices experimentNodes reference first second).mpr sameCells,
    contrast⟩

/-- The nonzero reduced-ratio criterion. The coordinate semantics for all
models and the open realization are the two mathematical inputs. -/
theorem identifiable_iff_reduced_ratio_uses_intrinsic_coordinates
    {Coordinates : Type} [Finite Coordinates]
    (experimentNodes : Experiment → List Var) (vertices : Enumerated Var)
    (reference : ReferenceValues Value)
    (coordinateOfCell : IntrinsicCell graph bidirected experimentNodes reference → Coordinates)
    (coordinates : PositiveModel.{v, w} Value graph bidirected → Coordinates → ℝ)
    (correctCells : ∀ model cell, intrinsicCells model cell = coordinates model (coordinateOfCell cell))
    {numerator denominator : MvPolynomial Coordinates ℝ}
    (hNumerator : numerator ≠ 0) (hDenominator : denominator ≠ 0)
    (hCoprime : IsRelPrime numerator denominator)
    (defined : PositiveModel.{v, w} Value graph bidirected → Prop)
    (target : PositiveModel.{v, w} Value graph bidirected → ℝ)
    (targetRatio : ∀ model, defined model →
      target model = MvPolynomial.eval (coordinates model) numerator /
        MvPolynomial.eval (coordinates model) denominator)
    {region : Set (Coordinates → ℝ)} (nonempty : region.Nonempty) (isOpen : IsOpen region)
    (denominatorNonzero : ∀ point ∈ region, MvPolynomial.eval point denominator ≠ 0)
    (realization : ∀ point ∈ region, ∃ model, defined model ∧ coordinates model = point) :
    CtfLean.Identifiable (supplied experimentNodes) defined target ↔
    (∀ i ∈ numerator.vars, ∃ cell, coordinateOfCell cell = i) ∧
      (∀ i ∈ denominator.vars, ∃ cell, coordinateOfCell cell = i) := by
  classical
  constructor
  · intro identified
    have allAvailable (i : Coordinates) (survives : i ∈ numerator.vars ∨ i ∈ denominator.vars) :
        ∃ cell, coordinateOfCell cell = i := by
      by_contra unavailable
      obtain ⟨first, second, firstDefined, secondDefined, same, contrast⟩ :=
        countermodels_of_open_intrinsic_realization experimentNodes vertices reference coordinateOfCell
          i (fun cell h => unavailable ⟨cell, h⟩) hNumerator hDenominator hCoprime survives
          nonempty isOpen denominatorNonzero defined target (fun point hp => by
            obtain ⟨model, hModel, hPoint⟩ := realization point hp
            refine ⟨model, hModel, funext fun cell => ?_, ?_⟩
            · rw [correctCells, hPoint]
            · rw [targetRatio model hModel, hPoint])
      exact contrast (identified firstDefined secondDefined same)
    exact ⟨fun i hi => allAvailable i (Or.inl hi), fun i hi => allAvailable i (Or.inr hi)⟩
  · rintro ⟨numeratorSupport, denominatorSupport⟩ first second firstDefined secondDefined same
    have cellsEqual := (supplied_eq_iff_intrinsic_cells_eq vertices experimentNodes reference
      first second).mp same
    have evalEqual (p : MvPolynomial Coordinates ℝ)
        (support : ∀ i ∈ p.vars, ∃ cell, coordinateOfCell cell = i) :
        MvPolynomial.eval (coordinates first) p = MvPolynomial.eval (coordinates second) p := by
      apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
      intro i hi _
      obtain ⟨cell, rfl⟩ := support i hi
      rw [← correctCells first cell, ← correctCells second cell]
      exact congrFun cellsEqual cell
    rw [targetRatio first firstDefined, targetRatio second secondDefined,
      evalEqual numerator numeratorSupport, evalEqual denominator denominatorSupport]

/-- The nonzero original denominator cuts a nonempty
open region out of any nonempty open coordinate realization. -/
theorem defined_slice_nonempty {Coordinates : Type} [Finite Coordinates]
    {region : Set (Coordinates → ℝ)} (nonempty : region.Nonempty) (isOpen : IsOpen region)
    {originalDenominator : MvPolynomial Coordinates ℝ} (notZero : originalDenominator ≠ 0) :
    (region ∩ {point | MvPolynomial.eval point originalDenominator ≠ 0}).Nonempty := by
  by_contra absent
  apply notZero
  apply OpenRatio.polynomials_eq_of_eval_eq_on_open nonempty isOpen
  intro point hp
  have evaluationIsZero : MvPolynomial.eval point originalDenominator = 0 := by
    by_contra nonzero
    exact absent ⟨point, hp, nonzero⟩
  simpa using evaluationIsZero

/-- The rational criterion keeps the domain of the original ratio. The
particular open region need only realize coordinates, not exclude zeros
of the original denominator in advance. -/
theorem original_ratio_identifiable_iff_reduced_support
    {Coordinates : Type} [Finite Coordinates]
    (experimentNodes : Experiment → List Var) (vertices : Enumerated Var)
    (reference : ReferenceValues Value)
    (coordinateOfCell : IntrinsicCell graph bidirected experimentNodes reference → Coordinates)
    (coordinates : PositiveModel.{v, w} Value graph bidirected → Coordinates → ℝ)
    (correctCells : ∀ model cell, intrinsicCells model cell = coordinates model (coordinateOfCell cell))
    {common numerator denominator : MvPolynomial Coordinates ℝ}
    (hNumerator : numerator ≠ 0) (hOriginal : common * denominator ≠ 0)
    (hCoprime : IsRelPrime numerator denominator)
    {region : Set (Coordinates → ℝ)} (nonempty : region.Nonempty) (isOpen : IsOpen region)
    (realization : ∀ point ∈ region, ∃ model, coordinates model = point) :
    CtfLean.Identifiable (supplied experimentNodes)
      (fun model => MvPolynomial.eval (coordinates model) (common * denominator) ≠ 0)
      (fun model => MvPolynomial.eval (coordinates model) (common * numerator) /
        MvPolynomial.eval (coordinates model) (common * denominator)) ↔
    (∀ i ∈ numerator.vars, ∃ cell, coordinateOfCell cell = i) ∧
      (∀ i ∈ denominator.vars, ∃ cell, coordinateOfCell cell = i) := by
  have hDen : denominator ≠ 0 := fun h => hOriginal (by rw [h, mul_zero])
  let definedRegion := region ∩ {point | MvPolynomial.eval point (common * denominator) ≠ 0}
  have openSlice : IsOpen definedRegion := isOpen.inter
    (isClosed_singleton.isOpen_compl.preimage (MvPolynomial.continuous_eval _))
  apply identifiable_iff_reduced_ratio_uses_intrinsic_coordinates experimentNodes vertices reference
    coordinateOfCell coordinates correctCells hNumerator hDen hCoprime
    (region := definedRegion) (nonempty := defined_slice_nonempty nonempty isOpen hOriginal)
    (isOpen := openSlice)
  · intro model defined
    simp only [map_mul] at defined ⊢
    exact CtfLean.cancel_common_factor _ _ _ (fun h => defined (by rw [h, zero_mul]))
  · intro point hp h
    apply hp.2
    rw [map_mul, h, mul_zero]
  · intro point hp
    obtain ⟨model, evaluates⟩ := realization point hp.1
    exact ⟨model, by rw [evaluates]; exact hp.2, evaluates⟩

theorem consistent_available_event_identifiable
    (experimentNodes : Experiment → List Var) (vertices : Enumerated Var)
    (reference : ReferenceValues Value) {retained : Var → Prop}
    (dag : TermDAGEvaluation.TermDAG Value graph retained) (atoms : List (TermAtom Value graph))
    (represents : TermDAGEvaluation.Represents dag atoms)
    (consistent : ∀ block, IntrinsicSinks.District (IntrinsicKernelPath.ambient graph bidirected)
      retained block → TermDAGEvaluation.SymbolicallyConsistent dag block)
    (available : ∀ block, IntrinsicSinks.District (IntrinsicKernelPath.ambient graph bidirected)
      retained block → IsSuppliedIntrinsic graph bidirected experimentNodes block) :
    CtfLean.Identifiable (supplied experimentNodes) (fun _ => True)
      (fun model : PositiveModel.{v, w} Value graph bidirected =>
        mass model.law (fun state => termEventHolds model.mechanism.toModel state atoms)) := by
  intro first second _ _ equal
  exact UnconditionalSuccess.normalized_event_identified experimentNodes vertices reference dag
    atoms represents consistent available first.mechanism second.mechanism first.law second.law
    first.independent second.independent first.positive second.positive
    (fun q row => congrFun (congrFun equal q) row)

#print axioms supplied_eq_iff_intrinsic_cells_eq
#print axioms countermodels_of_open_intrinsic_realization
#print axioms identifiable_iff_reduced_ratio_uses_intrinsic_coordinates
#print axioms original_ratio_identifiable_iff_reduced_support
#print axioms consistent_available_event_identifiable

end CtfLean.RealWeights
