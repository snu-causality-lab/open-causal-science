import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CounterfactualQueryExpression
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ConditionalOracleComposition

/-! The returned unconditional expression evaluates the query in a native
SCM with an arbitrary measurable exogenous space, and supplies the
successful factor-oracle interface used by conditional composition. -/

namespace CtfLean.MeasurableQueryExpression

open WorldTerms FiniteExogenous Congruence TermDAGEvaluation
open CanonicalTermDAG NormalizedComponentAtoms TermRatioSemantics RenamedTermDAG
open IntrinsicSinks IntrinsicKernelPath SourceCoordinates IdentifyTrace
open ComparisonCongruence RenamedNormalization UniformEvidenceReduction
open NamedDomainEnlargement NamedLocalCriterion MeasurableSCMCompression
open CounterfactualQueryExpression UniformConditionalTheorem

universe w
variable {V : Type} [Fintype V] {Name : V → Type} {graph : WorldTerms.Graph V}
variable {bidirected : V → V → Prop} {Experiment : Type}
variable (atoms : List (TermAtom Name graph))

local notation "Normal" => blockAtoms atoms (fun _ => True)
local notation "Nodes" => HasNode Normal
local notation "DAG" => canonical Normal

/-- Compile a single factor template. For any finite naming alphabet and any
native compatible positive SCM, replay uses that model's supplied kernels and
returns its native term probability. The exogenous space is unrestricted. -/
theorem named_measurable_query_expression_of_accepting_traces
    (experiments : Experiment → List V) (enumeration : Enumerated V)
    (consistent : ¬ Inconsistent atoms) (unique : OneNodePerVariable Normal)
    (symbolicConsistency : ∀ block, District (ambient graph bidirected) Nodes block →
      SymbolicallyConsistent DAG block)
    (accepts : ∀ block, District (ambient graph bidirected) Nodes block → ∃ q,
      (∀ x, block x → x ∈ experiments q) ∧ ∃ reductions,
        Run (ambient graph bidirected) (fun x => x ∈ experiments q) block true reductions) :
    ∃ factors : List (FactorTemplate Experiment V),
      ∀ [DecidableEq V] (Value : V → Type) (names : ∀ x, Name x → Value x)
        (reference : ReferenceValues Value) (model : PositiveSCM.{0,w} Value graph bidirected),
        let dag := renameDAG names DAG
        CounterfactualQueryExpression.evaluate
          (instantiate dag factors (selectedAssignments enumeration dag reference) reference.reference)
          reference (model.val.supplied experiments) = model.val.termMass (atoms.map (renameAtom names)) := by
  obtain ⟨factors, specification⟩ := named_query_expression_of_accepting_traces atoms
    experiments enumeration consistent unique symbolicConsistency accepts
  refine ⟨factors, ?_⟩
  intro _ Value names reference model
  let domains (x : V) : Enumerated (Value x) :=
    ⟨KernelPrograms.values reference x, KernelPrograms.values_complete reference x⟩
  let finite := compress enumeration domains reference.reference model
  have given := specification Value names reference finite
  rw [compressed_supplied enumeration domains reference.reference model experiments] at given
  exact given.trans (finiteLaw_termMass enumeration domains reference.reference model.val
    (atoms.map (renameAtom names)))

/-- Supply the actual successful unconditional reply used by the
conditional composition. Graph choices are certified by the traces. -/
noncomputable def factorExpressionOfAcceptedTraces
    (experiments : Experiment → List V) (enumeration : Enumerated V)
    (consistent : ¬ Inconsistent atoms) (unique : OneNodePerVariable Normal)
    (symbolicConsistency : ∀ block, District (ambient graph bidirected) Nodes block →
      SymbolicallyConsistent DAG block)
    (accepts : ∀ block, District (ambient graph bidirected) Nodes block → ∃ q,
      (∀ x, block x → x ∈ experiments q) ∧ ∃ reductions,
        Run (ambient graph bidirected) (fun x => x ∈ experiments q) block true reductions) :
    FactorExpression experiments bidirected atoms := by
  classical
  let checked := named_measurable_query_expression_of_accepting_traces.{0} atoms
    experiments enumeration consistent unique symbolicConsistency accepts
  let factors := Classical.choose checked
  refine ⟨fun alphabet data => ?_, ?_⟩
  · let dag := renameDAG alphabet.interpret DAG
    let reference := referenceValues alphabet
    exact CounterfactualQueryExpression.evaluate
      (instantiate dag factors (selectedAssignments enumeration dag reference) reference.reference) reference data
  · intro alphabet _ model
    exact Classical.choose_spec checked alphabet.carrier alphabet.interpret (referenceValues alphabet) model

omit [Fintype V] in
private theorem inconsistent_native_event_zero {Value : V → Type} (names : ∀ x, Name x → Value x)
    (preserved : FactorNamesAreDistinct atoms names) (model : SCM.{0,w} Value graph bidirected)
    (inconsistent : Inconsistent atoms) : model.termMass (atoms.map (renameAtom names)) = 0 := by
  obtain ⟨x, a, b, different, equality⟩ := inconsistent
  have occurring := derives_appears equality
  have empty : {state : model.State | termEventHolds model.mechanism.toModel state
      (atoms.map (renameAtom names))} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro state accepted
    exact different (preserved x a b occurring.1 occurring.2
      (renamed_derives_eval_eq names model.mechanism.toModel state accepted equality))
  unfold SCM.termMass SCM.eventMass MeasurableCompression.realMass
  rw [empty]
  exact MeasureTheory.measureReal_empty

/-- An inconsistent query also supplies the oracle's successful zero
expression, with only its occurring names required to remain distinct. -/
def factorExpressionOfInconsistent (experiments : Experiment → List V)
    (inconsistent : Inconsistent atoms) : FactorExpression experiments bidirected atoms :=
  ⟨fun _ _ => 0, fun _ preserved model => (inconsistent_native_event_zero atoms _ preserved model.val inconsistent).symm⟩

#print axioms named_measurable_query_expression_of_accepting_traces
#print axioms factorExpressionOfAcceptedTraces
#print axioms factorExpressionOfInconsistent

end CtfLean.MeasurableQueryExpression
