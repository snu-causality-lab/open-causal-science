import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CanonicalNormalizedDAG
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PositiveRecordedCounterpair

/-! A selected-assignment witness can now be lifted on the canonical
normal-form DAG using its checked representation and ancestry. -/

namespace CtfLean.CanonicalRecordingWitness

open WorldTerms Congruence FiniteExogenous TermDAGEvaluation KernelFactorization
open CanonicalTermDAG CanonicalNormalizedDAG NormalizedComponentAtoms
open DomainExtension RecordTermEmbedding PositiveRecordedCounterpair TermRatioSemantics

universe u v
variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var} {retained : Var → Prop}

def queryAssignment (dag : TermDAG Value graph retained) (fallback : Valuation Value) :
    Assignment Value retained :=
  fun x present => (dag.query x present).getD (fallback x)

theorem queryAssignment_agrees (dag : TermDAG Value graph retained) (fallback : Valuation Value) :
    AgreesWithQuery dag (queryAssignment dag fallback) := by
  intro x present value required
  simp only [queryAssignment, required, Option.getD_some]

/-- With one node per retained variable, every full assignment is a
possible set of response-table outputs. -/
theorem assignment_has_response_tables (dag : TermDAG Value graph retained)
    (assignment : Assignment Value retained) (fallback : Valuation Value) :
    ∃ tables : ResponseState Value graph,
      dag.assignmentHolds (tableModel Value graph) assignment tables := by
  classical
  let tables : ResponseState Value graph :=
    fun x _ => if present : retained x then assignment x present else fallback x
  refine ⟨tables, (assignment_holds_iff_mechanisms dag (tableModel Value graph) tables assignment).mpr ?_⟩
  intro x present
  exact dite_eq_left present

section FiniteRecorder

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} [∀ x, Fintype (Value x)] {graph : Graph V}
variable {bidirected : V → V → Prop}

theorem canonical_recorded_counterpair {Experiment : Type}
    (nodes : Experiment → List V) (atoms : List (TermAtom Value graph))
    (consistent : ¬ Inconsistent atoms)
    (unique : OneNodePerVariable (blockAtoms atoms (fun _ => True)))
    (fallback : Valuation Value)
    (assignment : Assignment Value (HasNode (blockAtoms atoms (fun _ => True))))
    (agrees : AgreesWithQuery (canonical (blockAtoms atoms (fun _ => True))) assignment)
    (left right : RealWeights.PositiveModel.{0,0} Value graph bidirected)
    (same : RealWeights.supplied nodes left = RealWeights.supplied nodes right)
    (contrast :
      mass left.law ((canonical (blockAtoms atoms (fun _ => True))).assignmentHolds
        left.mechanism.toModel assignment) ≠
      mass right.law ((canonical (blockAtoms atoms (fun _ => True))).assignmentHolds
        right.mechanism.toModel assignment)) :
    let enlarge := extension (RecordDomains.shape graph Value)
      (canonical (blockAtoms atoms (fun _ => True))) assignment fallback
    ∃ first second : RealWeights.PositiveModel.{0,0} (RecordDomains.Recorded graph Value) graph bidirected,
      Nonempty (Fintype first.State) ∧ Nonempty (Fintype second.State) ∧
      RealWeights.supplied nodes first = RealWeights.supplied nodes second ∧
      termProbability first (atoms.map (includeAtom enlarge)) ≠
        termProbability second (atoms.map (includeAtom enlarge)) := by
  obtain ⟨represents, ancestral⟩ := normalized_canonical_dag atoms consistent unique
  exact positive_recorded_counterpairs_from_assignment nodes
    (canonical (blockAtoms atoms (fun _ => True))) assignment fallback atoms consistent
      represents agrees ancestral left right same contrast

end FiniteRecorder

#print axioms assignment_has_response_tables
#print axioms canonical_recorded_counterpair

end CtfLean.CanonicalRecordingWitness
