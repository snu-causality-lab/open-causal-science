import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RenamedTermDAG

/-! Extend a symbolic no-copy term DAG by one fresh output and one error
value per variable. These are distinct from every original name. -/

namespace CtfLean.FreshGuardAssignment

open WorldTerms TermDAGEvaluation RenamedTermDAG

universe u v

variable {V : Type u} {Name : V → Type v} {graph : Graph V} {retained : V → Prop}

abbrev Alphabet (Name : V → Type v) : V → Type v :=
  fun x => Name x ⊕ Bool

def includeName (x : V) (a : Name x) : Alphabet Name x :=
  .inl a

theorem includeName_injective (x : V) : Function.Injective (@includeName V Name x) :=
  fun _ _ same => Sum.inl.inj same

def error (x : V) : Alphabet Name x := .inr true

def select (dag : TermDAG Name graph retained) (x : V) (present : retained x) : Alphabet Name x :=
  match dag.query x present with
  | none => .inr false
  | some name => includeName x name

theorem selected_extends_query (dag : TermDAG Name graph retained) :
    AgreesWithQuery (renameDAG includeName dag) (select dag) := by
  intro x present a required
  unfold renameDAG at required
  cases query : dag.query x present with
  | none => simp [query] at required
  | some name =>
    simp only [query, Option.map_some, Option.some.injEq] at required
    simpa [select, query] using required

private theorem selected_ne_error (dag : TermDAG Name graph retained) (x : V)
    (present : retained x) : select dag x present ≠ error x := by
  unfold select error
  cases dag.query x present <;> simp [includeName]

private theorem requested_node_is_free (dag : TermDAG Name graph retained) (block : V → Prop)
    (x : V) (present : retained x)
    (requested : Requested (renameDAG includeName dag) block x (.node present)) :
    dag.query x present = none := by
  cases query : dag.query x present with
  | none => rfl
  | some name =>
    rcases requested with ⟨hx, _, equality⟩ | ⟨y, hy, _, edge, equality⟩
    · simp [TermDAG.nodeSetting, renameDAG, query] at equality
    · cases arg : dag.args y hy x edge <;>
        simp [TermDAG.argSetting, TermDAG.nodeSetting, renameDAG, renameArgument, arg, query] at equality

private theorem requested_literal_is_named (dag : TermDAG Name graph retained) (block : V → Prop)
    (x : V) (a : Alphabet Name x)
    (requested : Requested (renameDAG includeName dag) block x (.named a)) :
    ∃ name, a = includeName x name := by
  rcases requested with ⟨present, _, equality⟩ | ⟨y, present, _, edge, equality⟩
  · cases query : dag.query x present with
    | none => simp [TermDAG.nodeSetting, renameDAG, query] at equality
    | some name => exact ⟨name, by simpa [TermDAG.nodeSetting, renameDAG, query] using equality⟩
  · cases arg : dag.args y present x edge with
    | named name =>
      exact ⟨name, by simpa [TermDAG.argSetting, renameDAG, renameArgument, arg] using equality⟩
    | node source =>
      cases query : dag.query x source with
      | none => simp [TermDAG.argSetting, TermDAG.nodeSetting, renameDAG, renameArgument, arg, query] at equality
      | some name =>
        exact ⟨name, by simpa [TermDAG.argSetting, TermDAG.nodeSetting, renameDAG,
          renameArgument, arg, query] using equality⟩

theorem selected_distinguishes_requested_symbols (dag : TermDAG Name graph retained) (block : V → Prop)
    (x : V) (present : retained x) (a : Alphabet Name x)
    (node : Requested (renameDAG includeName dag) block x (.node present))
    (literal : Requested (renameDAG includeName dag) block x (.named a)) :
    select dag x present ≠ a := by
  obtain ⟨name, rfl⟩ := requested_literal_is_named dag block x a literal
  simp [select, requested_node_is_free dag block x present node, includeName]

theorem error_absent_from_selected_parent_row (dag : TermDAG Name graph retained)
    (x : V) (present : retained x) (p : V) (edge : graph.parent p x) :
    ((renameDAG includeName dag).args x present p edge).value (select dag) ≠ error p := by
  cases arg : dag.args x present p edge with
  | named a => simp [renameDAG, renameArgument, Argument.value, arg, error, includeName]
  | node parentPresent =>
    simpa [renameDAG, renameArgument, Argument.value, arg] using selected_ne_error dag p parentPresent

theorem error_absent_from_selected_output (dag : TermDAG Name graph retained)
    (x : V) (present : retained x) : select dag x present ≠ error x :=
  selected_ne_error dag x present

#print axioms selected_extends_query
#print axioms selected_distinguishes_requested_symbols
#print axioms error_absent_from_selected_parent_row

end CtfLean.FreshGuardAssignment
