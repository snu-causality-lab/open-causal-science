import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RecordDomains
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RecordedTermDAG

/-! A full-assignment contrast transfers to the actual query after
deterministic parent recording. Supplied kernels and graph independence
are preserved at every enlarged row. -/

namespace CtfLean.RecordedCounterpair

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open TermDAGEvaluation DomainExtension RecordTermEmbedding ParentRecording
open RecordedTermDAG

universe u v r s t l k
variable {Var : Type u} {Value : Var → Type v} {Recorded : Var → Type r} {graph : Graph Var}
variable {retained : Var → Prop}

theorem recorded_query_mass_eq_assignment
    (shape : ∀ x, Recorded x ≃ Value x × ParentValues Recorded graph x)
    (dag : TermDAG Value graph retained) (assignment : Assignment Value retained)
    (fallback : Valuation Value) (atoms : List (TermAtom Value graph))
    (represents : Represents dag atoms) (agrees : AgreesWithQuery dag assignment)
    (ancestral : ∀ x present, ReachesQuery dag x present)
    {State : Type s} (base : Model Value State graph) (law : FiniteLaw State ℝ) :
    mass law (fun state => termEventHolds (recordedModel shape base) state
      (atoms.map (includeAtom (extension shape dag assignment fallback)))) =
    mass law (dag.assignmentHolds base assignment) := by
  apply congrArg (mass law)
  funext state
  exact propext (recorded_query_iff_assignment shape dag assignment fallback base state
    atoms represents agrees ancestral)

theorem recorded_model_pair_has_query_contrast
    [Fintype Var] [∀ x, Fintype (Value x)]
    {Experiment : Type} {First : Type s} {Second : Type t} (bidirected : Var → Var → Prop)
    (experimentNodes : Experiment → List Var)
    (dag : TermDAG Value graph retained) (assignment : Assignment Value retained)
    (fallback : Valuation Value) (atoms : List (TermAtom Value graph))
    (represents : Represents dag atoms) (agrees : AgreesWithQuery dag assignment)
    (ancestral : ∀ x present, ReachesQuery dag x present)
    (first : LocalModel.{u, v, s, l} Value First graph)
    (second : LocalModel.{u, v, t, k} Value Second graph)
    (firstLaw : FiniteLaw First ℝ) (secondLaw : FiniteLaw Second ℝ)
    (firstCompatible : Compatible first firstLaw bidirected)
    (secondCompatible : Compatible second secondLaw bidirected)
    (same : ∀ experiment row, kernelMass first.toModel firstLaw (fun x => x ∈ experimentNodes experiment) row =
      kernelMass second.toModel secondLaw (fun x => x ∈ experimentNodes experiment) row)
    (contrast : mass firstLaw (dag.assignmentHolds first.toModel assignment) ≠
      mass secondLaw (dag.assignmentHolds second.toModel assignment)) :
    let shape := RecordDomains.shape graph Value
    let firstRecorded := recordedLocalModel shape first
    let secondRecorded := recordedLocalModel shape second
    let query := atoms.map (includeAtom (extension shape dag assignment fallback))
    (∀ x, Nonempty (Fintype (RecordDomains.Recorded graph Value x))) ∧
    Compatible firstRecorded firstLaw bidirected ∧ Compatible secondRecorded secondLaw bidirected ∧
    (∀ experiment row,
      kernelMass firstRecorded.toModel firstLaw (fun x => x ∈ experimentNodes experiment) row =
      kernelMass secondRecorded.toModel secondLaw (fun x => x ∈ experimentNodes experiment) row) ∧
    mass firstLaw (fun state => termEventHolds firstRecorded.toModel state query) ≠
      mass secondLaw (fun state => termEventHolds secondRecorded.toModel state query) := by
  let shape := RecordDomains.shape graph Value
  refine ⟨fun x => ⟨RecordDomains.finiteRecorded graph Value x⟩,
    recorded_compatible shape first firstLaw bidirected firstCompatible,
    recorded_compatible shape second secondLaw bidirected secondCompatible, ?_, ?_⟩
  · simpa only [recordedLocalModel_toModel] using supplied_kernel_agreement_recorded shape
      experimentNodes first.toModel second.toModel firstLaw secondLaw same
  · intro equal
    apply contrast
    simp only [recordedLocalModel_toModel] at equal
    rw [recorded_query_mass_eq_assignment shape dag assignment fallback atoms represents agrees ancestral
      first.toModel firstLaw, recorded_query_mass_eq_assignment shape dag assignment fallback atoms represents agrees
      ancestral second.toModel secondLaw] at equal
    exact equal

#print axioms recorded_query_mass_eq_assignment
#print axioms recorded_model_pair_has_query_contrast

end CtfLean.RecordedCounterpair
