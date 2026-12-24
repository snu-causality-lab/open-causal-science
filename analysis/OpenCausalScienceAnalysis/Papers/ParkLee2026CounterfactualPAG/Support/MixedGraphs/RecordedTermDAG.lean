import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RecordTermEmbedding
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ParentRecording

/-! A deterministic parent record turns one full ancestral assignment
of a typed term DAG into its renamed query event. -/

namespace CtfLean.RecordedTermDAG

open WorldTerms FiniteExogenous TermDAGEvaluation DomainExtension
open RecordTermEmbedding ParentRecording

universe u v r e
variable {Var : Type u} {Value : Var → Type v} {Recorded : Var → Type r} {graph : Graph Var}
variable {retained : Var → Prop} {Exo : Type e}
variable (shape : ∀ x, Recorded x ≃ Value x × ParentValues Recorded graph x)
variable (dag : TermDAG Value graph retained) (assignment : Assignment Value retained)
variable (fallback : Valuation Value) (model : Model Value Exo graph) (state : Exo)

local notation "Embed" => embedValue shape dag assignment fallback

private def argumentTerm {p : Var} : Argument Value retained p → Term Value graph p
  | .named a => .constant p a
  | .node present => dag.term p present

private noncomputable def recordedEval {x : Var} (term : Term Value graph x) : Recorded x :=
  (mapTerm Embed term).eval (recordedModel shape model) state

private theorem recorded_node_iff (x : Var) (present : retained x) :
    recordedEval shape dag assignment fallback model state (dag.term x present) = Embed x (assignment x present) ↔
      model.mechanism x state (fun p edge => project shape p
        (recordedEval shape dag assignment fallback model state (argumentTerm dag (dag.args x present p edge)))) =
        assignment x present ∧
      ∀ p edge, recordedEval shape dag assignment fallback model state (argumentTerm dag (dag.args x present p edge)) =
        Embed p ((dag.args x present p edge).value assignment) := by
  let inputs (p : Var) (edge : graph.parent p x) :=
    recordedEval shape dag assignment fallback model state (argumentTerm dag (dag.args x present p edge))
  have evalNode : recordedEval shape dag assignment fallback model state (dag.term x present) =
      (recordedModel shape model).mechanism x state inputs := by
    unfold recordedEval
    rw [TermDAG.term]
    rfl
  rw [evalNode, recorded_mechanism_eq_iff]
  have projected : project shape x (Embed x (assignment x present)) = assignment x present :=
    first_embedValue shape dag assignment fallback x _
  rw [projected, embedValue_at_assignment]
  constructor
  · rintro ⟨value, parents⟩
    exact ⟨value, fun p edge => (congrFun (congrFun parents p) edge).symm⟩
  · rintro ⟨value, parents⟩
    refine ⟨value, ?_⟩
    funext p edge
    exact (parents p edge).symm

private theorem recorded_node_values_of_assignment
    (holds : dag.assignmentHolds model assignment state) (x : Var) (present : retained x) :
    recordedEval shape dag assignment fallback model state (dag.term x present) = Embed x (assignment x present) := by
  have oldRows := (assignment_holds_iff_mechanisms dag model state assignment).mp holds
  revert present
  refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction (C := fun x => ∀ present : retained x,
    recordedEval shape dag assignment fallback model state (dag.term x present) = Embed x (assignment x present)) x ?_
  intro x ih present
  have inputs (p : Var) (edge : graph.parent p x) :
      recordedEval shape dag assignment fallback model state (argumentTerm dag (dag.args x present p edge)) =
        Embed p ((dag.args x present p edge).value assignment) := by
    cases chosen : dag.args x present p edge with
    | named a => rfl
    | node parentPresent => exact ih p (graph.parentBefore edge) parentPresent
  apply (recorded_node_iff shape dag assignment fallback model state x present).mpr
  refine ⟨?_, inputs⟩
  have sameInputs : (fun p edge => project shape p
      (recordedEval shape dag assignment fallback model state (argumentTerm dag (dag.args x present p edge)))) =
      (fun p edge => (dag.args x present p edge).value assignment) := by
    funext p edge
    rw [inputs p edge]
    exact first_embedValue shape dag assignment fallback p _
  rw [sameInputs]
  exact oldRows x present

private theorem recorded_node_values_of_queries
    (agrees : AgreesWithQuery dag assignment)
    (queries : ∀ x present a, dag.query x present = some a →
      recordedEval shape dag assignment fallback model state (dag.term x present) = Embed x a)
    {x : Var} {present : retained x} (reaches : ReachesQuery dag x present) :
    recordedEval shape dag assignment fallback model state (dag.term x present) = Embed x (assignment x present) := by
  induction reaches with
  | query present queried =>
    exact (queries _ present _ queried).trans (congrArg (Embed _) (agrees _ present _ queried).symm)
  | @argument x p inX inP edge chosen _ ih =>
    have parent := ((recorded_node_iff shape dag assignment fallback model state x inX).mp ih).2 p edge
    simpa only [chosen, argumentTerm, Argument.value] using parent

private theorem recorded_assignment_of_node_values
    (values : ∀ x present, recordedEval shape dag assignment fallback model state (dag.term x present) =
      Embed x (assignment x present)) :
    dag.assignmentHolds model assignment state := by
  apply (assignment_holds_iff_mechanisms dag model state assignment).mpr
  intro x present
  obtain ⟨output, parents⟩ :=
    (recorded_node_iff shape dag assignment fallback model state x present).mp (values x present)
  have sameInputs : (fun p edge => (dag.args x present p edge).value assignment) =
      (fun p edge => project shape p
        (recordedEval shape dag assignment fallback model state (argumentTerm dag (dag.args x present p edge)))) := by
    funext p edge
    rw [parents p edge]
    exact (first_embedValue shape dag assignment fallback p _).symm
  unfold TermDAG.mechanismHolds
  rw [sameInputs]
  exact output

/-- In the deterministic recorder the renamed term event holds exactly
on the chosen full ancestral assignment of the base model. -/
theorem recorded_query_iff_assignment
    (atoms : List (TermAtom Value graph)) (represents : Represents dag atoms)
    (agrees : AgreesWithQuery dag assignment) (ancestral : ∀ x present, ReachesQuery dag x present) :
    termEventHolds (recordedModel shape model) state
      (atoms.map (includeAtom (extension shape dag assignment fallback))) ↔
        dag.assignmentHolds model assignment state := by
  let includeQueryAtom := includeAtom (graph := graph) (extension shape dag assignment fallback)
  constructor
  · intro holds
    apply recorded_assignment_of_node_values shape dag assignment fallback model state
    intro x present
    apply recorded_node_values_of_queries shape dag assignment fallback model state agrees _ (ancestral x present)
    intro y inY a queried
    let atom : TermAtom Value graph := ⟨y, dag.term y inY, a⟩
    have member : atom ∈ atoms := (represents atom).mpr ⟨y, inY, a, queried, rfl⟩
    exact holds (includeQueryAtom atom) (List.mem_map.mpr ⟨atom, member, rfl⟩)
  · intro holds image member
    obtain ⟨atom, original, rfl⟩ := List.mem_map.mp member
    obtain ⟨x, present, a, queried, rfl⟩ := (represents atom).mp original
    change recordedEval shape dag assignment fallback model state (dag.term x present) = Embed x a
    exact (recorded_node_values_of_assignment shape dag assignment fallback model state holds x present).trans
      (congrArg (Embed x) (agrees x present a queried))

#print axioms recorded_query_iff_assignment

end CtfLean.RecordedTermDAG
