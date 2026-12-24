import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelNormalization
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelOccurrences
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGKnownDiagramWorlds

/-! Connect the exact retained parallel treatment rows to the same
whole-event fixed-diagram countermodel used by the identification proof. -/

namespace CtfLean.PAGParallelRepeatedRows

open WorldTerms Congruence NormalizedComponentAtoms TaggedNormalizedSupport
open PAGParallelAncestry PAGParallelNormalization PAGParallelOccurrences
open CanonicalTermDAG PAGKnownDiagramWorlds FullPrimitiveWorldSemantics
open RepeatedVariableFailure

variable {V : Type} {Name : V → Type} {graph : WorldTerms.Graph V} {k : Nat}

private theorem subterm_preserves_mechanism {s x y : V}
    {root : Term Name graph x} {term : Term Name graph y}
    (below : Subterm root term) (used : UsesMechanism s term) : UsesMechanism s root := by
  induction below with
  | root => exact used
  | argument p edge _ ih => exact .inr ⟨p, edge, ih used⟩

private theorem uses_mechanism_subterm {s x : V} (term : Term Name graph x) :
    UsesMechanism s term → ∃ args : (p : V) → graph.parent p s → Term Name graph p,
      Subterm term (.mechanism s args) := by
  induction term with
  | constant => intro impossible; exact impossible.elim
  | mechanism x args ih =>
    intro used
    rcases used with here | ⟨p, edge, child⟩
    · subst s
      exact ⟨args, .root _⟩
    · obtain ⟨args', below⟩ := ih p edge child
      exact ⟨args', .argument p edge below⟩

variable [DecidableEq V] [Fintype V] (query : ParallelQuery Name k)

abbrev originalAtoms :=
  [compileAtom graph query.plan query.atom]

/-- The actual canonical DAG support, in the terminology of the
known-diagram kernel criterion, is the treatment-deleted ancestry set. -/
theorem normalized_nodes_iff_ancestry (s : V) :
    HasNode (blockAtoms (originalAtoms (graph := graph) query) (fun _ => True)) s ↔
      ReachWithin graph.parent (· ≠ query.treatment) s query.outcome := by
  rw [← exact_parallel_normalized_support_iff query s]
  constructor
  · rintro ⟨args, atom, present, below | impossible⟩
    · exact ⟨atom, present, subterm_preserves_mechanism below (.inl rfl)⟩
    · cases impossible
  · rintro ⟨atom, present, used⟩
    obtain ⟨args, below⟩ := uses_mechanism_subterm atom.term used
    exact ⟨args, atom, present, .inl below⟩

private def outcomeArgs (p : V) (_ : graph.parent p query.outcome) :=
  compile graph query.plan (Fin.last k) p

omit [Fintype V] in
private theorem original_as_mechanism :
    compileAtom graph query.plan query.atom =
      targetAtom (.mechanism query.outcome (outcomeArgs query)) query.outcomeValue := by
  unfold compileAtom ParallelQuery.atom
  simp only
  rw [compile, query.receiver_outcome_unassigned]
  rfl

private theorem retained_atom :
    compileAtom graph query.plan query.atom ∈
      blockAtoms (originalAtoms (graph := graph) query) (fun _ => True) := by
  simp only [originalAtoms, original_as_mechanism]
  exact (normalized_atom_iff _ query.outcomeValue _).mpr rfl

omit [Fintype V] in
private theorem consistent :
    ¬ Inconsistent (originalAtoms (graph := graph) query) := by
  simp only [originalAtoms, original_as_mechanism]
  exact singleton_mechanism_consistent _ query.outcomeValue

/-- Two actually retained treatment contexts with distinct named inputs
violate the manuscript's one-node-per-variable test after normalization. -/
theorem distinct_treatment_rows_fail_one_node {x : V} (edge : graph.parent query.treatment x)
    {a b : Name query.treatment} (different : a ≠ b)
    (one : HasTreatmentRow query edge a) (two : HasTreatmentRow query edge b) :
    ¬ OneNodePerVariable (blockAtoms (originalAtoms (graph := graph) query) (fun _ => True)) := by
  intro unique
  obtain ⟨left, right, first, second, rowsDifferent⟩ :=
    two_hard_labels_yield_distinct_occurrences query edge different one two
  have used := retained_atom (graph := graph) query
  exact rowsDifferent (unique x left right
    ⟨_, used, .inl first⟩ ⟨_, used, .inl second⟩)

variable [∀ v, Fintype (Name v)] {bidirected : V → V → Prop}

/-- The counterpair disagrees on the original parallel event while
agreeing on its entire positive observational input. -/
theorem distinct_treatment_rows_give_original_counterpair
    (symmetric : ∀ x y, bidirected x y → bidirected y x) (loopless : ∀ x, ¬ bidirected x x)
    {x : V} (edge : graph.parent query.treatment x) {a b : Name query.treatment}
    (different : a ≠ b) (one : HasTreatmentRow query edge a) (two : HasTreatmentRow query edge b) :
    OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) query.plan [query.atom] := by
  apply of_observational_term_counterpair symmetric loopless
  exact repeated_variable_counterpair_with_rational_private_roots observationMenu bidirected
    (originalAtoms (graph := graph) query) (consistent query)
    (distinct_treatment_rows_fail_one_node query edge different one two)

#print axioms normalized_nodes_iff_ancestry
#print axioms distinct_treatment_rows_fail_one_node
#print axioms distinct_treatment_rows_give_original_counterpair

end CtfLean.PAGParallelRepeatedRows
