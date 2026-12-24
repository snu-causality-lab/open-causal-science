import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.IdentifyKernelProgram
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NamedCanonicalUnconditionalSuccess

/-! Compile the successful unconditional branch to a sum of products of
kernel calls. The returned expression takes only the supplied kernels. -/

namespace CtfLean.CounterfactualQueryExpression

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization Congruence TermDAGEvaluation
open CanonicalTermDAG CanonicalNormalizedDAG NormalizedComponentAtoms TermRatioSemantics
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource SourceCoordinates IdentifyTrace
open RenamedTermDAG ComparisonCongruence NamedCanonicalUnconditionalSuccess
open KernelPrograms IdentifyKernelProgram

universe e v
variable {V : Type} {Experiment : Type e} {Value : V → Type v}
variable {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}

/-- One factor, including the random coordinates used to form its row. -/
structure FactorTemplate (Experiment : Type e) (V : Type) where
  retained : List V
  source : SourceProgram Experiment V

/-- A call on a full row after instantiating the names and summation indices. -/
structure KernelCall (Experiment : Type e) (Value : V → Type v) where
  source : SourceProgram Experiment V
  row : Valuation Value

/-- The outer list indexes the sum, the inner lists contain one product's factors. -/
abbrev Expression (Experiment : Type e) (Value : V → Type v) := List (List (KernelCall Experiment Value))

/-- Arithmetic evaluation uses only the supplied input kernels and domain enumerations. -/
def evaluate [DecidableEq V] {Weight : Type} [Add Weight] [Zero Weight] [Mul Weight] [Div Weight] [One Weight]
    (expression : Expression Experiment Value) (reference : ReferenceValues Value)
    (data : Experiment → Kernel Value Weight) : Weight :=
  (expression.map fun factors => (factors.map fun call => call.source.evaluate reference data call.row).prod).sum

/-- Instantiate one copy of the kernel product for every allowed assignment. -/
noncomputable def instantiate {retained : V → Prop} (dag : TermDAG Value graph retained)
    (factors : List (FactorTemplate Experiment V)) (assignments : List (Assignment Value retained))
    (fallback : Valuation Value) : Expression Experiment Value :=
  assignments.map fun assignment => factors.map fun factor =>
    ⟨factor.source, fullRow dag (fun x => x ∈ factor.retained) assignment fallback⟩

noncomputable def selectedAssignments {retained : V → Prop} (enumeration : Enumerated V)
    (dag : TermDAG Value graph retained) (reference : ReferenceValues Value) :
    List (Assignment Value retained) :=
  Classical.choose (finite_query_assignments dag enumeration
    (fun x => ⟨values reference x, values_complete reference x⟩) reference.reference)

theorem selectedAssignments_spec {retained : V → Prop} (enumeration : Enumerated V)
    (dag : TermDAG Value graph retained) (reference : ReferenceValues Value) :
    (selectedAssignments enumeration dag reference).Nodup ∧
      ∀ assignment, assignment ∈ selectedAssignments enumeration dag reference ↔ AgreesWithQuery dag assignment :=
  Classical.choose_spec (finite_query_assignments dag enumeration
    (fun x => ⟨values reference x, values_complete reference x⟩) reference.reference)

variable [Fintype V] {Name : V → Type}
variable (atoms : List (TermAtom Name graph))

local notation "Normal" => blockAtoms atoms (fun _ => True)
local notation "Nodes" => HasNode Normal
local notation "DAG" => canonical Normal

/-- Return a graph-derived factor template and certify the resulting sum of
products for the original event over every concrete finite alphabet. -/
theorem named_query_expression_of_accepting_traces {Experiment : Type}
    (experimentNodes : Experiment → List V) (enumeration : Enumerated V)
    (consistent : ¬ Inconsistent atoms) (unique : OneNodePerVariable Normal)
    (symbolicConsistency : ∀ block, District (ambient graph bidirected) Nodes block →
      SymbolicallyConsistent DAG block)
    (accepts : ∀ block, District (ambient graph bidirected) Nodes block → ∃ q,
      (∀ x, block x → x ∈ experimentNodes q) ∧ ∃ reductions,
        Run (ambient graph bidirected) (fun x => x ∈ experimentNodes q) block true reductions) :
    ∃ factors : List (FactorTemplate Experiment V),
      ∀ [DecidableEq V] (Value : V → Type) (names : ∀ x, Name x → Value x)
        (reference : ReferenceValues Value) (model : RealWeights.PositiveModel.{0,0} Value graph bidirected),
        let dag := renameDAG names DAG
        evaluate (instantiate dag factors (selectedAssignments enumeration dag reference) reference.reference)
          reference (RealWeights.supplied experimentNodes model) =
          termProbability model (atoms.map (renameAtom names)) := by
  obtain ⟨vertices, all⟩ := enumeration
  obtain ⟨blocks, actual, covered, separated⟩ := districts_exist vertices all (ambient graph bidirected) Nodes
  let constructed (block : {b // b ∈ blocks}) := accepted_experiment_has_source_program
    experimentNodes ⟨vertices, all⟩ (district_induces_district (actual block.val block.property))
    (accepts block.val (actual block.val block.property))
  classical
  let factorFor (block : {b // b ∈ blocks}) : FactorTemplate Experiment V :=
    ⟨(Finset.univ.filter block.val).toList, Classical.choose (constructed block)⟩
  refine ⟨blocks.attach.map factorFor, ?_⟩
  intro _ Value names reference model
  let dag := renameDAG names DAG
  let assignments := selectedAssignments ⟨vertices, all⟩ dag reference
  have factorScope (block : {b // b ∈ blocks}) :
      (fun x => x ∈ (factorFor block).retained) = block.val := by
    funext x
    apply propext
    simp [factorFor]
  have factorEval (block : {b // b ∈ blocks}) :
      (factorFor block).source.evaluate reference (RealWeights.supplied experimentNodes model) =
        kernelMass model.mechanism.toModel model.law block.val :=
    Classical.choose_spec (constructed block) Value reference model
  have expresses := renameDAG_represents names DAG Normal (normalized_canonical_dag atoms consistent unique).1
  have original : termProbability model (atoms.map (renameAtom names)) =
      mass model.law (dag.holds model.mechanism.toModel) := by
    unfold termProbability
    apply congrArg (mass model.law)
    funext state
    apply propext
    exact (renamed_original_iff_normalized_atoms atoms names model.mechanism.toModel state consistent).trans
      (termEventHolds_iff_dag dag _ expresses model.mechanism.toModel state)
  have listing := selectedAssignments_spec ⟨vertices, all⟩ dag reference
  have blockCover (x : V) : Nodes x ↔ unionOf blocks x := Iff.of_eq (congrFun covered.symm x)
  have actualConsistency (block : V → Prop) (member : block ∈ blocks) : SymbolicallyConsistent dag block :=
    renameDAG_symbolicallyConsistent names DAG block (symbolicConsistency block (actual block member))
  have sumProduct := dag_event_mass_eq_kernel_sum dag model.mechanism model.law bidirected model.independent
    blocks separated blockCover actualConsistency assignments listing.1 listing.2 reference.reference
  change evaluate (instantiate dag (blocks.attach.map factorFor) assignments reference.reference) reference
    (RealWeights.supplied experimentNodes model) = termProbability model (atoms.map (renameAtom names))
  rw [original, sumProduct]
  simp only [evaluate, instantiate, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro assignment _
  apply congrArg List.prod
  calc
    _ = blocks.attach.map (fun b => kernelMass model.mechanism.toModel model.law b.val
          (fullRow dag b.val assignment reference.reference)) := by
      apply List.map_congr_left
      intro block _
      rw [factorScope block, factorEval block]
    _ = _ := by
      let factor (block : V → Prop) := kernelMass model.mechanism.toModel model.law block
        (fullRow dag block assignment reference.reference)
      change blocks.attach.map (factor ∘ Subtype.val) = blocks.map factor
      rw [← List.map_map, List.attach_map_subtype_val]

omit [Fintype V] in
/-- The contradiction branch returns the empty sum for any name-preserving alphabet. -/
theorem named_zero_expression_of_inconsistent {Experiment : Type} {Actual : V → Type} [DecidableEq V]
    (experimentNodes : Experiment → List V) (names : ∀ x, Name x → Actual x)
    (injective : ∀ x, Function.Injective (names x)) (reference : ReferenceValues Actual)
    (inconsistent : Inconsistent atoms) (model : RealWeights.PositiveModel.{0,0} Actual graph bidirected) :
    evaluate ([] : Expression Experiment Actual) reference (RealWeights.supplied experimentNodes model) =
      termProbability model (atoms.map (renameAtom names)) := by
  rw [renamed_unconditional_zero_of_inconsistent atoms names inconsistent injective model]
  rfl

#print axioms named_query_expression_of_accepting_traces
#print axioms named_zero_expression_of_inconsistent

end CtfLean.CounterfactualQueryExpression
