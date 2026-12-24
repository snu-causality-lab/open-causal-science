import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ExecutableRetainedDistricts
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ExecutableKernelGuards
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ExecutableDAGCanonical

/-! Compute the successful structural branch of unconditional Evidence
from the typed input event, causal diagram, and supplied experiments. -/

namespace CtfLean.ExecutableUnconditionalDecision

open WorldTerms Congruence TermDAGEvaluation CanonicalTermDAG NormalizedComponentAtoms
open ExecutableCongruence ExecutableDAGLookups ExecutableTermDAG ExecutableDAGCanonical
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource IdentifyTrace
open ExecutableIdentify ExecutableRetainedDistricts ExecutableKernelGuards

variable {V : Type} {Value : V → Type} {graph : WorldTerms.Graph V} {Experiment : Type}
variable [DecidableEq V] [∀ x, DecidableEq (Value x)]
variable (parents : Parents graph)
variable (complete : ∀ (x p : V) (edge : graph.parent p x), ⟨p, edge⟩ ∈ parents x)

/-- Check every computed c-component of the one-node-per-variable normal form. -/
def normalizedGuards (table : EdgeTable V) (vertices : List V) (normal : List (TermAtom Value graph)) : Bool :=
  letI : DecidablePred (Retained normal parents complete) := fun x =>
    inferInstanceAs (Decidable ((lookupMechanism parents complete normal x).isSome = true))
  let retained := retainedVertices parents complete normal vertices
  (districtLists table vertices retained).all (checkGuard (compiledDag normal parents complete) parents vertices)

/-- Return the computed district list and the first matching supplied experiment
for each district in the one-node-per-variable normal form. -/
def normalizedSources (table : EdgeTable V) (vertices : List V) (normal : List (TermAtom Value graph))
    (experimentIDs : List Experiment) (experiments : Experiment → List V) : List (List V × Option Experiment) :=
  districtSources table vertices (retainedVertices parents complete normal vertices) experimentIDs experiments

def normalizedAvailability (table : EdgeTable V) (vertices : List V) (normal : List (TermAtom Value graph))
    (experimentIDs : List Experiment) (experiments : Experiment → List V) : Bool :=
  (normalizedSources parents complete table vertices normal experimentIDs experiments).all fun source => source.2.isSome

/-- Decide the unconditional structural criterion. A contradiction succeeds
as the zero-probability branch. A normal form uses the copy, consistency, and
availability tests. -/
def decideUnconditional (table : EdgeTable V) (vertices : List V) (experimentIDs : List Experiment)
    (experiments : Experiment → List V) (atoms : List (TermAtom Value graph)) : Bool :=
  match normalizeEvent parents complete atoms with
  | none => true
  | some normal =>
      if hasMechanismCopies parents complete normal then false
      else normalizedGuards parents complete table vertices normal &&
        normalizedAvailability parents complete table vertices normal experimentIDs experiments

omit [DecidableEq V] [∀ x, DecidableEq (Value x)] in
private theorem transport_consistency {first second : V → Prop} (equal : first = second)
    (dag : TermDAG Value graph first) (block : V → Prop) :
    SymbolicallyConsistent (cast (congrArg (TermDAG Value graph) equal) dag) block ↔
      SymbolicallyConsistent dag block := by
  cases equal
  rfl

variable [Fintype V]
variable {bidirected : V → V → Prop}
variable (atoms : List (TermAtom Value graph))

local notation "Symbolic" => blockAtoms atoms (fun _ => True)
local notation "Nodes" => HasNode Symbolic
local notation "DAG" => canonical Symbolic

/-- The guard checks use the same retained scopes and settings as the
symbolic normal form in the unconditional theorem. -/
theorem normalizedGuards_spec (table : EdgeTable V) (sameGraph : table.graph = ambient graph bidirected)
    (vertices : List V) (covers : ∀ x, x ∈ vertices) {normal : List (TermAtom Value graph)}
    (output : normalizeEvent parents complete atoms = some normal)
    (noCopies : hasMechanismCopies parents complete normal = false) :
    normalizedGuards parents complete table vertices normal = true ↔
      ∀ block, District (ambient graph bidirected) Nodes block → SymbolicallyConsistent DAG block := by
  let : DecidablePred (Retained normal parents complete) := fun x =>
    inferInstanceAs (Decidable ((lookupMechanism parents complete normal x).isSome = true))
  let retained := retainedVertices parents complete normal vertices
  have nodesEq : asSet retained = Nodes := funext fun x => propext
    (normalize_retainedVertices parents complete normal atoms vertices covers output x)
  have retainedEq := normalize_retained_eq parents complete atoms normal output
  have compiledEq := normalize_compiledDag_eq_canonical parents complete atoms normal output noCopies
  have correct (block : List V) : checkGuard (compiledDag normal parents complete) parents vertices block = true ↔
      SymbolicallyConsistent DAG (asSet block) := by
    rw [checkGuard_spec _ parents complete vertices covers block, ← compiledEq]
    exact (transport_consistency retainedEq _ _).symm
  change (districtLists table vertices retained).all (checkGuard
    (compiledDag normal parents complete) parents vertices) = true ↔ _
  rw [List.all_eq_true]
  constructor
  · intro computation block district
    rw [← sameGraph, ← nodesEq] at district
    obtain ⟨candidate, listed, equality⟩ := (districtLists_spec table vertices covers retained block).mp district
    exact equality ▸ (correct candidate).mp (computation candidate listed)
  · intro consistent candidate listed
    have actual := (districtLists_spec table vertices covers retained (asSet candidate)).mpr ⟨candidate, listed, rfl⟩
    rw [sameGraph, nodesEq] at actual
    exact (correct candidate).mpr (consistent _ actual)

/-- The ordinary-kernel availability computed on the exact normal form. -/
theorem normalizedAvailability_spec (table : EdgeTable V) (sameGraph : table.graph = ambient graph bidirected)
    (vertices : List V) (covers : ∀ x, x ∈ vertices) {normal : List (TermAtom Value graph)}
    (output : normalizeEvent parents complete atoms = some normal)
    (experimentIDs : List Experiment) (completeExperiments : ∀ q, q ∈ experimentIDs)
    (experiments : Experiment → List V) :
    normalizedAvailability parents complete table vertices normal experimentIDs experiments = true ↔
      ∀ block, District (ambient graph bidirected) Nodes block →
        IsSuppliedIntrinsic graph bidirected experiments block := by
  have nodesEq : asSet (retainedVertices parents complete normal vertices) = Nodes := funext fun x => propext
    (normalize_retainedVertices parents complete normal atoms vertices covers output x)
  change allDistrictsAvailable table vertices (retainedVertices parents complete normal vertices)
    experimentIDs experiments = true ↔ _
  rw [allDistrictsAvailable_spec table sameGraph vertices covers _ experimentIDs completeExperiments experiments, nodesEq]

/-- Each selected experiment in the computed source list has an accepting
trace for its actual symbolic c-component. -/
theorem normalizedSources_selected_trace (table : EdgeTable V) (sameGraph : table.graph = ambient graph bidirected)
    (vertices : List V) (covers : ∀ x, x ∈ vertices) {normal : List (TermAtom Value graph)}
    (output : normalizeEvent parents complete atoms = some normal)
    (experimentIDs : List Experiment) (experiments : Experiment → List V) (block : List V) (q : Experiment)
    (listed : (block, some q) ∈ normalizedSources parents complete table vertices normal experimentIDs experiments) :
    District (ambient graph bidirected) Nodes (asSet block) ∧
      q ∈ experimentIDs ∧ (∀ x ∈ block, x ∈ experiments q) ∧ ∃ reductions,
        Run (ambient graph bidirected) (asSet (experiments q)) (asSet block) true reductions := by
  have nodesEq : asSet (retainedVertices parents complete normal vertices) = Nodes := funext fun x => propext
    (normalize_retainedVertices parents complete normal atoms vertices covers output x)
  have selected := districtSources_selected_trace table sameGraph vertices covers
    (retainedVertices parents complete normal vertices) experimentIDs experiments block q listed
  rwa [nodesEq] at selected

/-- The successful branches of the structural unconditional criterion. -/
def StructuralSuccess (bidirected : V → V → Prop) (experiments : Experiment → List V) : Prop :=
  Inconsistent atoms ∨ (¬ Inconsistent atoms ∧ OneNodePerVariable Symbolic ∧
    (∀ block, District (ambient graph bidirected) Nodes block → SymbolicallyConsistent DAG block) ∧
    ∀ block, District (ambient graph bidirected) Nodes block → IsSuppliedIntrinsic graph bidirected experiments block)

/-- The full Boolean decision computes the manuscript's structural branch
on the given finite vertex and experiment enumerations. -/
theorem decideUnconditional_spec (table : EdgeTable V) (sameGraph : table.graph = ambient graph bidirected)
    (vertices : List V) (covers : ∀ x, x ∈ vertices) (experimentIDs : List Experiment) (completeExperiments : ∀ q, q ∈ experimentIDs)
    (experiments : Experiment → List V) :
    decideUnconditional parents complete table vertices experimentIDs experiments atoms = true ↔
      StructuralSuccess atoms bidirected experiments := by
  cases result : normalizeEvent parents complete atoms with
  | none =>
    have inconsistent := (normalizeEvent_none_iff parents complete atoms).mp result
    simp [decideUnconditional, result, StructuralSuccess, inconsistent]
  | some normal =>
    have consistent : ¬ Inconsistent atoms := by
      intro bad
      cases result.symm.trans ((normalizeEvent_none_iff parents complete atoms).mpr bad)
    cases duplicates : hasMechanismCopies parents complete normal with
    | false =>
      have unique : OneNodePerVariable Symbolic := by
        by_contra bad
        have copy := (normalizeEvent_detects_mechanism_copies parents complete atoms result).mpr bad
        rw [duplicates] at copy
        contradiction
      simp [decideUnconditional, result, duplicates, StructuralSuccess, consistent, unique,
        normalizedGuards_spec parents complete atoms table sameGraph vertices covers result duplicates,
        normalizedAvailability_spec parents complete atoms table sameGraph vertices covers result
          experimentIDs completeExperiments experiments]
    | true =>
      have copy := (normalizeEvent_detects_mechanism_copies parents complete atoms result).mp duplicates
      simp [decideUnconditional, result, duplicates, StructuralSuccess, consistent, copy]

#print axioms normalizedGuards_spec
#print axioms normalizedAvailability_spec
#print axioms normalizedSources_selected_trace
#print axioms decideUnconditional_spec

end CtfLean.ExecutableUnconditionalDecision
