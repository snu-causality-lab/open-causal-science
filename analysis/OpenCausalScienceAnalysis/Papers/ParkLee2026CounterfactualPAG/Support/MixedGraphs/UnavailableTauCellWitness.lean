import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RestrictedTauKernels
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.OpenRatio

/-! Vary an actual unavailable district kernel corner. All supplied
experiments and all ordinary kernels on disjoint retained vertices stay fixed. -/

namespace CtfLean.UnavailableTauCellWitness

open WorldTerms FiniteExogenous KernelSemantics CompleteMomentLabels
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource SourceCoordinates
open ControlledTau EvidenceTauRealization SourceTauCoordinates RestrictedTauKernels

variable {V : Type} [Fintype V] [DecidableEq V] {Experiment : Type}
variable {Value : V → Type} {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}
variable [∀ x, Fintype (Value x)] [∀ x, DecidableEq (Value x)]
variable [∀ x, Fintype (ResponseTable Value graph x)]
variable [∀ x, DecidableEq (ResponseTable Value graph x)]

private abbrev JointKey (reference : Valuation Value) :=
  Key (admissible := Connected bidirected) (graph := graph) reference

private abbrev SCM (Value : V → Type) (graph : WorldTerms.Graph V) (bidirected : V → V → Prop) :=
  RealWeights.PositiveModel.{0,0} Value graph bidirected

/-- When a connected district is unavailable, each selected nonreference
sink corner of its ordinary kernel can vary on a fiber of the supplied kernels.
Any disjoint retaining set has the same ordinary kernel in the two models. -/
theorem unavailable_district_kernel_counterpair
    (experimentNodes : Experiment → List V) (vertices : Enumerated V)
    (reference : ReferenceValues Value)
    (different : ∀ v, ∀ a : Value v, ∃ b, b ≠ a)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (atLeastTwo : ∀ v, 1 < Fintype.card (Value v))
    {retained block : V → Prop} (district : District (ambient graph bidirected) retained block)
    (unavailable : ¬ IsSuppliedIntrinsic graph bidirected experimentNodes block)
    (targetRow : Valuation Value)
    (nonreference : ∀ v, SinkKernels.IsSink graph block v → targetRow v ≠ reference.reference v) :
    ∃ first second : SCM Value graph bidirected,
      RealWeights.supplied experimentNodes first = RealWeights.supplied experimentNodes second ∧
      kernelMass first.mechanism.toModel first.law block targetRow ≠
        kernelMass second.mechanism.toModel second.law block targetRow ∧
      ∀ other : V → Prop, (∀ v, other v → ¬ block v) → ∀ row,
        kernelMass first.mechanism.toModel first.law other row =
          kernelMass second.mechanism.toModel second.law other row := by
  classical
  let synthetic := retainingExperiment retained
  let cell : RealWeights.IntrinsicCell graph bidirected synthetic reference :=
    ⟨block, district_intrinsic_in_retainingExperiment district, targetRow, nonreference⟩
  let axis : JointKey (graph := graph) (bidirected := bidirected) reference.reference := cellKey cell
  have blockAt (v : V) : v ∈ axis.1.val ↔ block v := mem_cellKey cell v
  have missing (actual : RealWeights.IntrinsicCell graph bidirected experimentNodes reference) :
      cellKey actual ≠ axis := by
    intro same
    have available := (available_tau_keys_iff (experimentNodes := experimentNodes)
      (reference := reference) axis).mp ⟨actual, same⟩
    have blockEquality : (fun v => v ∈ axis.1.val) = block :=
      funext fun v => propext (blockAt v)
    exact unavailable (blockEquality ▸ available)

  obtain ⟨region, isOpen, includes, realize⟩ :=
    attainable_open_actual_tau (graph := graph) bidirected reference.reference symmetric atLeastTwo different
  obtain ⟨left, leftIn, right, rightIn, agrees, delta⟩ :=
    OpenRatio.differing_ratio_on_a_fiber axis
      (numerator := MvPolynomial.X axis) (denominator := 1)
      (MvPolynomial.X_ne_zero _) one_ne_zero isRelPrime_one_right
      (Or.inl (by simp)) ⟨_, includes⟩ isOpen (fun point _ => by simp)
  have axisDiff : left axis ≠ right axis := by
    simpa only [MvPolynomial.eval_X, map_one, div_one] using delta
  obtain ⟨first, firstTau, _⟩ := realize left leftIn
  obtain ⟨second, secondTau, _⟩ := realize right rightIn
  refine ⟨first, second, ?_, ?_, ?_⟩
  · apply (supplied_eq_iff_available_tau_eq (experimentNodes := experimentNodes)
      (reference := reference) vertices first second).mpr
    intro actual
    rw [firstTau, secondTau]
    exact agrees _ (missing actual)
  · have leftIsAxis : kernelMass first.mechanism.toModel first.law block targetRow =
        actualTau bidirected reference.reference first axis :=
      intrinsic_cell_eq_tau first cell
    have rightIsAxis : kernelMass second.mechanism.toModel second.law block targetRow =
        actualTau bidirected reference.reference second axis :=
      intrinsic_cell_eq_tau second cell
    rw [leftIsAxis, rightIsAxis, firstTau, secondTau]
    exact axisDiff
  · intro other disjoint
    apply kernel_eq_of_tau_agreement_within vertices reference other first second
    intro key inside
    have distinct : key ≠ axis := by
      intro equal
      obtain ⟨v, belongs⟩ := axis.1.property.1
      exact disjoint v (inside v (equal.symm ▸ belongs)) ((blockAt v).mp belongs)
    rw [firstTau, secondTau]
    exact agrees _ distinct

#print axioms unavailable_district_kernel_counterpair

end CtfLean.UnavailableTauCellWitness
