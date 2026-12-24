import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TermDAGEvaluation
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.DomainExtension
import Mathlib.Logic.Equiv.Basic

/-! The named-value embedding places the selected output at its selected
enlarged parent row, recursively in graph order. -/

namespace CtfLean.RecordTermEmbedding

open WorldTerms FiniteExogenous TermDAGEvaluation DomainExtension

universe u v r
variable {Var : Type u} {Value : Var → Type v} {Recorded : Var → Type r} {graph : Graph Var}
variable {retained : Var → Prop}
variable (shape : ∀ x, Recorded x ≃ Value x × ParentValues Recorded graph x)
variable (dag : TermDAG Value graph retained) (assignment : Assignment Value retained)
variable (fallback : Valuation Value)

private noncomputable def parentValueAt (x : Var) (value : Value x) (p : Var) (edge : graph.parent p x) :
    Value p := by
  classical
  exact if present : retained x then
    if value = assignment x present then (dag.args x present p edge).value assignment else fallback p
  else fallback p

noncomputable def embedValue (x : Var) (value : Value x) : Recorded x :=
  (shape x).symm (value, fun p edge => embedValue p (parentValueAt dag assignment fallback x value p edge))
termination_by graph.rank x
decreasing_by exact graph.parentBefore ‹graph.parent _ _›

@[simp]
theorem first_embedValue (x : Var) (value : Value x) :
    (shape x (embedValue shape dag assignment fallback x value)).1 = value := by
  rw [embedValue, Equiv.apply_symm_apply]

theorem embedValue_injective (x : Var) : Function.Injective (embedValue shape dag assignment fallback x) := by
  intro a b same
  simpa only [first_embedValue] using congrArg (fun value => (shape x value).1) same

theorem embedValue_at_assignment (x : Var) (present : retained x) :
    shape x (embedValue shape dag assignment fallback x (assignment x present)) =
      (assignment x present, fun p edge => embedValue shape dag assignment fallback p
        ((dag.args x present p edge).value assignment)) := by
  rw [embedValue, Equiv.apply_symm_apply]
  congr 1
  funext p edge
  simp [parentValueAt, present]

noncomputable def extension : Extension Value Recorded where
  project x value := (shape x value).1
  embed := embedValue shape dag assignment fallback
  project_embed := first_embedValue shape dag assignment fallback

inductive ReachesQuery (dag : TermDAG Value graph retained) : (x : Var) → retained x → Prop where
  | query {x : Var} (present : retained x) {value : Value x}
      (queried : dag.query x present = some value) : ReachesQuery dag x present
  | argument {x p : Var} {inX : retained x} {inP : retained p} (edge : graph.parent p x)
      (uses : dag.args x inX p edge = .node inP)
      (reaches : ReachesQuery dag x inX) : ReachesQuery dag p inP

#print axioms first_embedValue
#print axioms embedValue_at_assignment
#print axioms embedValue_injective

end CtfLean.RecordTermEmbedding
