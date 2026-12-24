import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.WorldTerms

/-!
# Fresh full assignments for normalized term DAGs

CTF-IDC Appendix G, lem:fresh. The DAG may contain several nodes of the
same variable. Its interface records the consequences of syntactic sharing
and of replacing forced proper subterms before constructing the DAG.
-/

namespace CtfLean.FreshTermDAG

open WorldTerms

universe u v n

variable {Var : Type u} {Name : Var → Type v} {graph : Graph Var} {Node : Var → Type n}

structure NormalizedDAG (Name : Var → Type v) (graph : Graph Var) (Node : Var → Type n) where
  requested : (x : Var) → Node x → Option (Name x)
  argument : (x : Var) → Node x → (p : Var) → graph.parent p x → Name p ⊕ Node p
  unique : ∀ x (left right : Node x), argument x left = argument x right → left = right
  argumentUnqueried : ∀ x (node : Node x) p (edge : graph.parent p x) (child : Node p),
    argument x node p edge = .inr child → requested p child = none

variable (dag : NormalizedDAG Name graph Node)

/-- Use one fresh value per unqueried node and reserve a separate error value. -/
abbrev Alphabet (x : Var) := Option (Name x ⊕ {node : Node x // dag.requested x node = none})

def named {x : Var} (name : Name x) : Alphabet dag x := some (.inl name)

def fresh {x : Var} (node : Node x) (unqueried : dag.requested x node = none) :
    Alphabet dag x := some (.inr ⟨node, unqueried⟩)

def assigned (x : Var) (node : Node x) : Alphabet dag x :=
  match request : dag.requested x node with
  | none => fresh dag node request
  | some a => named dag a

theorem assigned_query {x : Var} {node : Node x} {a : Name x}
    (request : dag.requested x node = some a) : assigned dag x node = named dag a := by
  unfold assigned
  split <;> simp_all

theorem assigned_unqueried {x : Var} {node : Node x}
    (unqueried : dag.requested x node = none) : assigned dag x node = fresh dag node unqueried := by
  unfold assigned
  split <;> simp_all

theorem assigned_ne_error (x : Var) (node : Node x) : assigned dag x node ≠ none := by
  unfold assigned
  split <;> simp [named, fresh]

def argumentValue (p : Var) : Name p ⊕ Node p → Alphabet dag p
  | .inl name => named dag name
  | .inr other => assigned dag p other

def row (x : Var) (node : Node x) (p : Var) (edge : graph.parent p x) :
    Alphabet dag p :=
  argumentValue dag p (dag.argument x node p edge)

theorem row_ne_error (x : Var) (node : Node x) (p : Var) (edge : graph.parent p x) :
    row dag x node p edge ≠ none := by
  unfold row
  cases dag.argument x node p edge with
  | inl a => simp [argumentValue, named]
  | inr other => exact assigned_ne_error dag p other

/-- Distinct nodes of one variable must use different selected parent rows. -/
theorem row_injective (x : Var) {left right : Node x} (same : row dag x left = row dag x right) :
    left = right := by
  apply dag.unique x left right
  funext p edge
  have values := congrFun (congrFun same p) edge
  unfold row at values
  cases hl : dag.argument x left p edge with
  | inl a =>
      cases hr : dag.argument x right p edge with
      | inl b =>
          simpa [hl, hr, argumentValue, named] using values
      | inr r =>
          have unqueried := dag.argumentUnqueried x right p edge r hr
          simp [hl, hr, argumentValue, assigned_unqueried dag unqueried, named, fresh] at values
  | inr l =>
      have unqueriedL := dag.argumentUnqueried x left p edge l hl
      cases hr : dag.argument x right p edge with
      | inl b =>
          simp [hl, hr, argumentValue, assigned_unqueried dag unqueriedL, named, fresh] at values
      | inr r =>
          have unqueriedR := dag.argumentUnqueried x right p edge r hr
          simpa [hl, hr, argumentValue, assigned_unqueried dag unqueriedL,
            assigned_unqueried dag unqueriedR, fresh] using values

/-- Interpret the shared representation as the existing typed structural term. -/
def term (x : Var) (node : Node x) : Term (Alphabet dag) graph x :=
  .mechanism x (fun p edge =>
    match dag.argument x node p edge with
    | .inl a => .constant p (named dag a)
    | .inr next => term p next)
termination_by graph.rank x
decreasing_by exact graph.parentBefore edge

def RowEnabled := (x : Var) → Node x → Prop

/-- Assign the selected output at enabled rows, and the error at other rows. -/
noncomputable def model (enabled : RowEnabled (Node := Node)) : Model (Alphabet dag) Unit graph := by
  classical
  exact ⟨fun x _ inputs =>
    if matched : ∃ node, row dag x node = inputs ∧ enabled x node
    then assigned dag x (Classical.choose matched)
    else none⟩

theorem model_on_row (enabled : RowEnabled (Node := Node)) (x : Var) (node : Node x)
    (ok : enabled x node) :
    (model dag enabled).mechanism x () (row dag x node) = assigned dag x node := by
  unfold model
  dsimp only
  have matched : ∃ other, row dag x other = row dag x node ∧ enabled x other := ⟨node, rfl, ok⟩
  rw [dite_eq_left matched, row_injective dag x (Classical.choose_spec matched).1]

theorem model_off_row (enabled : RowEnabled (Node := Node)) (x : Var)
    (inputs : (p : Var) → graph.parent p x → Alphabet dag p)
    (rejected : ∀ node, row dag x node = inputs → ¬ enabled x node) :
    (model dag enabled).mechanism x () inputs = none := by
  unfold model
  dsimp only
  exact dite_eq_right (fun ⟨node, same, ok⟩ => rejected node same ok)

/-- A node succeeds when its row is enabled and each argument node succeeds. -/
def EnabledBelow (enabled : RowEnabled (Node := Node)) (x : Var) (node : Node x) : Prop :=
  enabled x node ∧ ∀ p (edge : graph.parent p x) child,
    dag.argument x node p edge = .inr child → EnabledBelow enabled p child
termination_by graph.rank x
decreasing_by exact graph.parentBefore edge

theorem eval_selected_or_error (enabled : RowEnabled (Node := Node)) (x : Var) (node : Node x) :
    (EnabledBelow dag enabled x node →
      (term dag x node).eval (model dag enabled) () = assigned dag x node) ∧
    (¬ EnabledBelow dag enabled x node →
      (term dag x node).eval (model dag enabled) () = none) := by
  classical
  refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction
    (C := fun v => ∀ n,
      (EnabledBelow dag enabled v n →
        (term dag v n).eval (model dag enabled) () = assigned dag v n) ∧
      (¬ EnabledBelow dag enabled v n →
        (term dag v n).eval (model dag enabled) () = none)) x ?_ node
  intro v ih n
  let inputs : (p : Var) → graph.parent p v → Alphabet dag p :=
    fun p edge => (match dag.argument v n p edge with
      | .inl a => Term.constant p (named dag a)
      | .inr next => term dag p next).eval (model dag enabled) ()
  have evaluates : (term dag v n).eval (model dag enabled) () =
      (model dag enabled).mechanism v () inputs := by rw [term.eq_def]; rfl
  let parentsEnabled := ∀ p (edge : graph.parent p v) child,
    dag.argument v n p edge = .inr child → EnabledBelow dag enabled p child
  have compareInputs (parents : parentsEnabled) : inputs = row dag v n := by
    funext p edge
    cases input : dag.argument v n p edge with
    | inl a => simp [inputs, row, input, argumentValue, Term.eval]
    | inr next =>
      simp only [inputs, row, input, argumentValue]
      exact (ih p (graph.parentBefore edge) next).1 (parents p edge next input)
  constructor
  · intro accepted
    rw [EnabledBelow.eq_def] at accepted
    rw [evaluates, compareInputs accepted.2]
    exact model_on_row dag enabled v n accepted.1
  · intro rejected
    rw [evaluates]
    by_cases parents : parentsEnabled
    · rw [compareInputs parents]
      apply model_off_row
      intro other same active
      have sameNode := row_injective dag v same
      exact rejected (by rw [EnabledBelow.eq_def]; exact ⟨sameNode ▸ active, parents⟩)
    · obtain ⟨p, edge, child, actual, notEnabled⟩ :
        ∃ (p : Var) (edge : graph.parent p v) (child : Node p),
          dag.argument v n p edge = .inr child ∧ ¬ EnabledBelow dag enabled p child := by
        apply Classical.byContradiction
        intro noFail
        apply parents
        intro p edge child actual
        apply Classical.byContradiction
        intro failure
        exact noFail ⟨p, edge, child, actual, failure⟩
      have inputIsError : inputs p edge = none := by
        simpa only [inputs, actual] using (ih p (graph.parentBefore edge) child).2 notEnabled
      apply model_off_row
      intro other same _
      have error := congrFun (congrFun same p) edge
      rw [inputIsError] at error
      exact row_ne_error dag v other p edge error

private theorem enabled_below_of_all (enabled : RowEnabled (Node := Node))
    (enabledAll : ∀ x (node : Node x), enabled x node) (x : Var) (node : Node x) :
    EnabledBelow dag enabled x node := by
  refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction
    (C := fun v => ∀ n, EnabledBelow dag enabled v n) x ?_ node
  intro v ih n
  rw [EnabledBelow.eq_def]
  exact ⟨enabledAll v n, fun p edge next _ => ih p (graph.parentBefore edge) next⟩

theorem fresh_full_assignment_exists :
    ∃ scm : Model (Alphabet dag) Unit graph,
      ∀ x (node : Node x), (term dag x node).eval scm () = assigned dag x node :=
  ⟨model dag (fun _ _ => True), fun x node =>
    (eval_selected_or_error dag _ x node).1 (enabled_below_of_all dag _ (fun _ _ => trivial) x node)⟩

/-- A source node feeds the target through zero or more node arguments. -/
inductive Feeds : {x : Var} → Node x → {y : Var} → Node y → Prop where
  | self {x : Var} (node : Node x) : Feeds node node
  | into {x p y : Var} {source : Node x} {child : Node p} {target : Node y}
      (edge : graph.parent p y) (feeds : Feeds source child)
      (input : dag.argument y target p edge = .inr child) : Feeds source target

private theorem feeds_enabled_of_target {x y : Var} {source : Node x} {target : Node y}
    (enabled : RowEnabled (Node := Node)) (feeds : Feeds dag source target)
    (targetEnabled : EnabledBelow dag enabled y target) : enabled x source := by
  induction feeds with
  | self =>
    rw [EnabledBelow.eq_def] at targetEnabled
    exact targetEnabled.1
  | into edge _ input ih =>
    rw [EnabledBelow.eq_def] at targetEnabled
    exact ih (targetEnabled.2 _ edge _ input)

def Queried {State : Type} (scm : Model (Alphabet dag) State graph) (state : State) : Prop :=
  ∀ x (node : Node x) a, dag.requested x node = some a →
    (term dag x node).eval scm state = named dag a

abbrev ReachesQuery :=
  ∀ x (node : Node x), ∃ (y : Var) (target : Node y) (a : Name y),
    dag.requested y target = some a ∧ Feeds dag node target

theorem queried_iff_all_enabled (enabled : RowEnabled (Node := Node)) (reaches : ReachesQuery dag) :
    Queried dag (model dag enabled) () ↔ ∀ x (node : Node x), enabled x node := by
  constructor
  · intro correct x node
    obtain ⟨y, target, a, request, feeds⟩ := reaches x node
    have eval := correct y target a request
    have below : EnabledBelow dag enabled y target := by
      apply Classical.byContradiction
      intro failure
      have error := (eval_selected_or_error dag enabled y target).2 failure
      rw [error] at eval
      cases eval
    exact feeds_enabled_of_target dag enabled feeds below
  · intro all x node a request
    rw [(eval_selected_or_error dag enabled x node).1
      (enabled_below_of_all dag enabled all x node), assigned_query dag request]

#print axioms row_injective
#print axioms eval_selected_or_error
#print axioms fresh_full_assignment_exists
#print axioms queried_iff_all_enabled

end CtfLean.FreshTermDAG
