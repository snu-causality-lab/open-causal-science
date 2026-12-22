import Std

/-!
# Typed world semantics and structural terms

Formal counterpart of the world semantics and nested compilation equation in
PAG Appendix F, and the structural term grammar in Evidence Section 3. A finite
world list is independent of the graph. A rank on the variables certifies
that each parent precedes its child in the chosen graph. The same exogenous
state is passed to every mechanism call. The pointwise theorems below do not
require a probability measure, even if the exogenous state has a continuous
distribution. They make no identification or complexity claim.
-/

namespace CtfLean.WorldTerms

universe u v w

variable {Var : Type u} {Value : Var → Type v} {Exo : Type w}

/-- Only directed parent slots are needed for pointwise semantics. -/
structure Graph (Var : Type u) where
  parent : Var → Var → Prop
  rank : Var → Nat
  parentBefore : ∀ {p x}, parent p x → rank p < rank x

structure Model (Value : Var → Type v) (Exo : Type w) (graph : Graph Var) where
  mechanism : (x : Var) → Exo → ((p : Var) → graph.parent p x → Value p) → Value x

abbrev Valuation (Value : Var → Type v) := (x : Var) → Value x
abbrev HardIntervention (Value : Var → Type v) := (x : Var) → Option (Value x)

/-- Natural intervention refers to the same variable in an earlier world. -/
inductive Assignment (Value : Var → Type v) {n : Nat} (world : Fin n) (x : Var) where
  | unassigned
  | hard (value : Value x)
  | natural (source : Fin n) (earlier : source.val < world.val)

abbrev WorldPlan (Value : Var → Type v) (n : Nat) :=
  (world : Fin n) → (x : Var) → Assignment Value world x

/-- Resolve natural assignments before evaluating any unfixed mechanism in this world. -/
def resolveWorld {n : Nat} (plan : WorldPlan Value n) (world : Fin n)
    (prior : (source : Fin n) → source.val < world.val → Valuation Value) :
    HardIntervention Value :=
  fun x =>
    match plan world x with
    | .unassigned => none
    | .hard a => some a
    | .natural source earlier => some (prior source earlier x)

/-- Evaluate a hard intervention at one exogenous state, in graph order. -/
def runHard {graph : Graph Var} (model : Model Value Exo graph) (state : Exo)
    (hard : HardIntervention Value) (x : Var) : Value x :=
  match hard x with
  | some a => a
  | none => model.mechanism x state (fun p _hp => runHard model state hard p)
termination_by graph.rank x
decreasing_by exact graph.parentBefore _hp

/-- Ordered execution requires only an evaluator for pointwise hard responses. -/
def runWorld {n : Nat} (hardEval : HardIntervention Value → Valuation Value)
    (plan : WorldPlan Value n) (world : Fin n) : Valuation Value :=
  hardEval (resolveWorld plan world (fun source _ => runWorld hardEval plan source))
termination_by world.val
decreasing_by assumption

/-- Every term is sorted by its output variable. A mechanism takes only its parent slots. -/
inductive Term (Value : Var → Type v) (graph : Graph Var) : Var → Type (max u v) where
  | constant (x : Var) (value : Value x) : Term Value graph x
  | mechanism (x : Var)
      (args : (p : Var) → graph.parent p x → Term Value graph p) : Term Value graph x

def Term.eval {graph : Graph Var} (model : Model Value Exo graph) (state : Exo) :
    {x : Var} → Term Value graph x → Value x
  | _, .constant _ a => a
  | _, .mechanism x args => model.mechanism x state (fun p hp => eval model state (args p hp))

/-- Compile world assignments and graph parent slots into the Evidence term grammar. -/
def compile {n : Nat} (graph : Graph Var) (plan : WorldPlan Value n)
    (world : Fin n) (x : Var) : Term Value graph x :=
  match plan world x with
  | .unassigned => .mechanism x (fun p _hp => compile graph plan world p)
  | .hard a => .constant x a
  | .natural source _earlier => compile graph plan source x
termination_by (world.val, graph.rank x)
decreasing_by
  · exact Prod.Lex.right _ (graph.parentBefore _hp)
  · exact Prod.Lex.left _ _ _earlier

private def precedes {n : Nat} (graph : Graph Var) (a b : Fin n × Var) : Prop :=
  Prod.Lex Nat.lt Nat.lt (a.1.val, graph.rank a.2) (b.1.val, graph.rank b.2)

private theorem precedesWellFounded {n : Nat} (graph : Graph Var) :
    WellFounded (precedes (n := n) graph) :=
  InvImage.wf (fun p : Fin n × Var => (p.1.val, graph.rank p.2))
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

/-- A compiled term returns the same value as the independently executed world. -/
theorem eval_compile_eq_runWorld {n : Nat} {graph : Graph Var}
    (model : Model Value Exo graph) (state : Exo)
    (plan : WorldPlan Value n) (world : Fin n) (x : Var) :
    (compile graph plan world x).eval model state =
      runWorld (runHard model state) plan world x := by
  suffices h : ∀ p : Fin n × Var,
      (compile graph plan p.1 p.2).eval model state =
        runWorld (runHard model state) plan p.1 p.2 from h (world, x)
  intro p
  refine (precedesWellFounded graph).induction (C := fun p : Fin n × Var =>
    (compile graph plan p.1 p.2).eval model state =
      runWorld (runHard model state) plan p.1 p.2) p ?_
  intro p ih
  rcases p with ⟨e, y⟩
  dsimp only
  rw [compile, runWorld, runHard]
  cases h : plan e y with
  | unassigned =>
    simp only [resolveWorld, h, Term.eval]
    apply congrArg (model.mechanism y state)
    funext parent edge
    calc
      _ = runWorld (runHard model state) plan e parent :=
        ih (e, parent) (Prod.Lex.right _ (graph.parentBefore edge))
      _ = _ := by rw [runWorld]
  | hard a =>
    simp only [resolveWorld, h, Term.eval]
  | natural source earlier =>
    simp only [resolveWorld, h]
    exact ih (source, y) (Prod.Lex.left _ _ earlier)

structure WorldAtom (Value : Var → Type v) (n : Nat) where
  world : Fin n
  var : Var
  value : Value var

structure TermAtom (Value : Var → Type v) (graph : Graph Var) where
  var : Var
  term : Term Value graph var
  value : Value var

def compileAtom {n : Nat} (graph : Graph Var) (plan : WorldPlan Value n)
    (atom : WorldAtom Value n) : TermAtom Value graph :=
  ⟨atom.var, compile graph plan atom.world atom.var, atom.value⟩

def worldEventHolds {n : Nat} (response : Fin n → Valuation Value)
    (atoms : List (WorldAtom Value n)) : Prop :=
  ∀ atom ∈ atoms, response atom.world atom.var = atom.value

def termEventHolds {graph : Graph Var} (model : Model Value Exo graph) (state : Exo)
    (atoms : List (TermAtom Value graph)) : Prop :=
  ∀ atom ∈ atoms, atom.term.eval model state = atom.value

/-- Pointwise equality of the original and compiled conjunctions. -/
theorem compiled_event_iff {n : Nat} {graph : Graph Var}
    (model : Model Value Exo graph) (state : Exo)
    (plan : WorldPlan Value n) (atoms : List (WorldAtom Value n)) :
    termEventHolds model state (atoms.map (compileAtom graph plan)) ↔
      worldEventHolds (runWorld (runHard model state) plan) atoms := by
  constructor
  · intro holds atom mem
    have eq := holds (compileAtom graph plan atom) (List.mem_map.mpr ⟨atom, mem, rfl⟩)
    change (compile graph plan atom.world atom.var).eval model state = atom.value at eq
    rwa [eval_compile_eq_runWorld] at eq
  · intro holds atom mem
    obtain ⟨source, originalMem, rfl⟩ := List.mem_map.mp mem
    change (compile graph plan source.world source.var).eval model state = source.value
    rw [eval_compile_eq_runWorld]
    exact holds source originalMem

/-- Pointwise matching under every hard intervention also matches all ordered worlds.
The hard evaluators may come from different graphs and coupled exogenous states. -/
theorem hard_response_agreement_implies_world_agreement {n : Nat}
    (left right : HardIntervention Value → Valuation Value)
    (agree : ∀ hard x, left hard x = right hard x) (plan : WorldPlan Value n) :
    ∀ world x, runWorld left plan world x = runWorld right plan world x := by
  have same : left = right := by
    funext hard x
    exact agree hard x
  rw [same]
  intro _ _
  rfl

theorem hard_response_agreement_implies_event_agreement {n : Nat}
    (left right : HardIntervention Value → Valuation Value)
    (agree : ∀ hard x, left hard x = right hard x) (plan : WorldPlan Value n)
    (atoms : List (WorldAtom Value n)) :
    worldEventHolds (runWorld left plan) atoms ↔ worldEventHolds (runWorld right plan) atoms := by
  constructor
  · intro h atom mem
    rw [← hard_response_agreement_implies_world_agreement left right agree plan]
    exact h atom mem
  · intro h atom mem
    rw [hard_response_agreement_implies_world_agreement left right agree plan]
    exact h atom mem

#print axioms eval_compile_eq_runWorld
#print axioms compiled_event_iff
#print axioms hard_response_agreement_implies_world_agreement
#print axioms hard_response_agreement_implies_event_agreement

end CtfLean.WorldTerms
