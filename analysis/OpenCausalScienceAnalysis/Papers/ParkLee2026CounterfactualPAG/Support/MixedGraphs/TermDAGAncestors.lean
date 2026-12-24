import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RecordTermEmbedding
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.Congruence

/-! Occurrence below a queried structural term gives the exact
parent-argument chain required by the recording construction. -/

namespace CtfLean.TermDAGAncestors

open WorldTerms Congruence TermDAGEvaluation RecordTermEmbedding

universe u v
variable {V : Type u} {Value : V → Type v} {graph : Graph V} {retained : V → Prop}
variable (dag : TermDAG Value graph retained)

private def argumentTerm {p : V} : Argument Value retained p → Term Value graph p
  | .named a => .constant p a
  | .node present => dag.term p present

private theorem argument_eq_given_term_eq {x : V} (member : retained x)
    {args : (p : V) → graph.parent p x → Term Value graph p}
    (same : dag.term x member = .mechanism x args) (p : V) (edge : graph.parent p x) :
    argumentTerm dag (dag.args x member p edge) = args p edge := by
  have asMechanism : dag.term x member =
      .mechanism x (fun p edge => argumentTerm dag (dag.args x member p edge)) := by
    rw [TermDAG.term]
    rfl
  have sameMechanism := asMechanism.symm.trans same
  have sameArgs : (fun p edge => argumentTerm dag (dag.args x member p edge)) = args := by
    injection sameMechanism
  exact congrFun (congrFun sameArgs p) edge

private theorem reaches_along_subterm {x y : V} {top : Term Value graph x} {bottom : Term Value graph y}
    (below : Subterm top bottom) :
    ∀ (inX : retained x), dag.term x inX = top → ReachesQuery dag x inX →
      ∀ (inY : retained y), dag.term y inY = bottom → ReachesQuery dag y inY := by
  induction below with
  | root _ =>
    intro inX _ reaches inY _
    exact reaches
  | @argument x y args p edge bottom below ih =>
    intro inX topEqual reaches inY bottomEqual
    have actualArg := argument_eq_given_term_eq dag inX topEqual p edge
    cases chosen : dag.args x inX p edge with
    | named value =>
      have constantEq : Term.constant (graph := graph) p value = args p edge := by
        simpa only [chosen, argumentTerm] using actualArg
      have impossible : Subterm (.constant p value) (dag.term y inY) := by
        rw [bottomEqual, constantEq]
        exact below
      rw [TermDAG.term] at impossible
      cases impossible
    | node inP =>
      have nodeEq : dag.term p inP = args p edge := by
        simpa only [chosen, argumentTerm] using actualArg
      exact ih inP nodeEq (.argument edge chosen reaches) inY bottomEqual

theorem reaches_of_subterm {x y : V} {inX : retained x} {inY : retained y}
    (below : Subterm (dag.term x inX) (dag.term y inY)) (reaches : ReachesQuery dag x inX) :
    ReachesQuery dag y inY :=
  reaches_along_subterm dag below inX rfl reaches inY rfl

/-- A DAG representing the query needs no additional reachability premise
for any retained node whose structural term actually occurs in the query. -/
theorem reaches_of_appears (atoms : List (TermAtom Value graph)) (represents : Represents dag atoms)
    {x : V} {present : retained x} (occurs : Appears atoms (dag.term x present)) :
    ReachesQuery dag x present := by
  obtain ⟨atom, member, occurrence⟩ := occurs
  rcases occurrence with below | impossible
  · obtain ⟨root, inRoot, value, queried, rfl⟩ := (represents atom).mp member
    exact reaches_of_subterm dag below (.query inRoot queried)
  · rw [TermDAG.term] at impossible
    cases impossible

#print axioms reaches_of_subterm
#print axioms reaches_of_appears

end CtfLean.TermDAGAncestors
