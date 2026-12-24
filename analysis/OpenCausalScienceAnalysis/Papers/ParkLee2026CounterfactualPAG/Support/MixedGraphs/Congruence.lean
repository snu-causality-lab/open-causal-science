import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.WorldTerms

/-!
# Ground congruence and normal forms of Evidence events

The closure carrier consists of the subterms of the given atoms and their
right-hand constants. This file checks the least closure and its pointwise
semantics in the same model and exogenous state. The normal form is specified
as a conjunction without regard to order or duplicates. The code does not model
the union–find implementation or the fresh-value model used for completeness
of ground congruence reasoning.
-/

namespace CtfLean.Congruence

open WorldTerms

universe u v w

variable {Var : Type u} {Value : Var → Type v} {Exo : Type w} {graph : Graph Var}

/-- The right term appears at or below the root of the left term. -/
inductive Subterm : {r x : Var} → Term Value graph r → Term Value graph x → Prop where
  | root {x} (term : Term Value graph x) : Subterm term term
  | argument {r x} {args : (p : Var) → graph.parent p r → Term Value graph p}
      (p : Var) (edge : graph.parent p r) {term : Term Value graph x}
      (below : Subterm (args p edge) term) : Subterm (.mechanism r args) term

def Appears (atoms : List (TermAtom Value graph)) {x : Var} (term : Term Value graph x) : Prop :=
  ∃ atom ∈ atoms, Subterm atom.term term ∨ Subterm (Term.constant atom.var atom.value) term

/-- Derivations only merge terms in the original carrier. -/
inductive Derives (atoms : List (TermAtom Value graph)) :
    {x : Var} → Term Value graph x → Term Value graph x → Prop where
  | hypothesis (atom : TermAtom Value graph) (mem : atom ∈ atoms) :
      Derives atoms atom.term (.constant atom.var atom.value)
  | refl {x} {term : Term Value graph x} (mem : Appears atoms term) : Derives atoms term term
  | symm {x} {left right : Term Value graph x} (eq : Derives atoms left right) :
      Derives atoms right left
  | trans {x} {left mid right : Term Value graph x}
      (leftEq : Derives atoms left mid) (rightEq : Derives atoms mid right) :
      Derives atoms left right
  | congr {x} {left right : (p : Var) → graph.parent p x → Term Value graph p}
      (leftMem : Appears atoms (Term.mechanism x left))
      (rightMem : Appears atoms (Term.mechanism x right))
      (argEq : ∀ p edge, Derives atoms (left p edge) (right p edge)) :
      Derives atoms (.mechanism x left) (.mechanism x right)

/-- Every derivation relates terms in the carrier. -/
theorem derives_appears {atoms : List (TermAtom Value graph)} {x : Var}
    {left right : Term Value graph x} (eq : Derives atoms left right) :
    Appears atoms left ∧ Appears atoms right := by
  induction eq with
  | hypothesis atom mem =>
    exact ⟨⟨atom, mem, .inl (.root _)⟩, ⟨atom, mem, .inr (.root _)⟩⟩
  | refl mem => exact ⟨mem, mem⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ leftIH rightIH => exact ⟨leftIH.1, rightIH.2⟩
  | congr leftMem rightMem _ _ => exact ⟨leftMem, rightMem⟩

/-- A sorted relation containing the atoms and obeying the congruence rules
contains every derivable equality. -/
theorem derives_least {atoms : List (TermAtom Value graph)}
    (R : {x : Var} → Term Value graph x → Term Value graph x → Prop)
    (hypothesis : ∀ atom ∈ atoms, R atom.term (.constant atom.var atom.value))
    (refl : ∀ {x : Var} {t : Term Value graph x}, Appears atoms t → R t t)
    (symm : ∀ {x : Var} {s t : Term Value graph x}, R s t → R t s)
    (trans : ∀ {x : Var} {s t w : Term Value graph x}, R s t → R t w → R s w)
    (congr : ∀ {x : Var} {left right : (p : Var) → graph.parent p x → Term Value graph p},
      Appears atoms (.mechanism x left) → Appears atoms (.mechanism x right) →
      (∀ p edge, R (left p edge) (right p edge)) →
      R (.mechanism x left) (.mechanism x right))
    {x : Var} {left right : Term Value graph x} (eq : Derives atoms left right) :
    R left right := by
  induction eq with
  | hypothesis atom mem => exact hypothesis atom mem
  | refl mem => exact refl mem
  | symm _ ih => exact symm ih
  | trans _ _ ihLeft ihRight => exact trans ihLeft ihRight
  | congr leftMem rightMem _ ih => exact congr leftMem rightMem ih

/-- Pointwise soundness. All terms in the derivation use one exogenous state. -/
theorem derives_eval_eq (model : Model Value Exo graph) (state : Exo)
    {atoms : List (TermAtom Value graph)} (holds : termEventHolds model state atoms)
    {x : Var} {left right : Term Value graph x} (eq : Derives atoms left right) :
    left.eval model state = right.eval model state := by
  induction eq with
  | hypothesis atom mem => exact holds atom mem
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ leftIH rightIH => exact leftIH.trans rightIH
  | congr _ _ _ ih =>
    simp only [Term.eval]
    apply congrArg (model.mechanism _ state)
    funext p edge
    exact ih p edge

def Inconsistent (atoms : List (TermAtom Value graph)) : Prop :=
  ∃ (x : Var) (a b : Value x), a ≠ b ∧ Derives atoms (.constant x a) (.constant x b)

/-- A collision of distinct names makes the original event empty. -/
theorem not_holds_of_inconsistent (model : Model Value Exo graph) (state : Exo)
    {atoms : List (TermAtom Value graph)} (bad : Inconsistent atoms) :
    ¬ termEventHolds model state atoms := by
  intro holds
  obtain ⟨_, _, _, distinct, eq⟩ := bad
  exact distinct (derives_eval_eq model state holds eq)

theorem forced_value_unique {atoms : List (TermAtom Value graph)} (consistent : ¬ Inconsistent atoms)
    {x : Var} {term : Term Value graph x} {a b : Value x}
    (left : Derives atoms term (.constant x a)) (right : Derives atoms term (.constant x b)) :
    a = b := by
  apply Classical.byContradiction
  intro distinct
  exact consistent ⟨x, a, b, distinct, .trans (.symm left) right⟩

/-- A partial assignment of a forced value to a term, indexed by its sort. -/
abbrev ForcedValue (Value : Var → Type v) (graph : Graph Var) :=
  {x : Var} → Term Value graph x → Option (Value x)

def IsSelection (atoms : List (TermAtom Value graph)) (selected : ForcedValue Value graph) : Prop :=
  ∀ {x : Var} (term : Term Value graph x) (a : Value x),
    selected term = some a ↔ Derives atoms term (.constant x a)

noncomputable def chooseForcedValue (atoms : List (TermAtom Value graph)) :
    ForcedValue Value graph := by
  classical
  exact fun {x} term =>
    if h : ∃ a, Derives atoms term (.constant x a) then some (Classical.choose h) else none

theorem chooseForcedValue_correct {atoms : List (TermAtom Value graph)}
    (consistent : ¬ Inconsistent atoms) : IsSelection atoms (chooseForcedValue atoms) := by
  intro x term a
  dsimp only [chooseForcedValue]
  split
  · rename_i present
    have forced := Classical.choose_spec present
    constructor
    · intro selected
      rwa [← Option.some.inj selected]
    · intro derives
      exact congrArg some (forced_value_unique consistent forced derives)
  · rename_i absent
    constructor
    · simp
    · intro derives
      exact False.elim (absent ⟨a, derives⟩)

/-- Replace the highest selected mechanism in each branch by its constant. -/
def replaceForced (selected : ForcedValue Value graph) :
    {x : Var} → Term Value graph x → Term Value graph x
  | _, .constant x a => .constant x a
  | _, .mechanism x args =>
    match selected (.mechanism x args) with
    | some a => .constant x a
    | none => .mechanism x (fun p edge => replaceForced selected (args p edge))

/-- Apply simultaneous replacements strictly below the retained root. -/
def normalizeProper (selected : ForcedValue Value graph) :
    {x : Var} → Term Value graph x → Term Value graph x
  | _, .constant x a => .constant x a
  | _, .mechanism x args => .mechanism x (fun p edge => replaceForced selected (args p edge))

/-- The conjunction over the retained equations after replacement.
Named terms are omitted, and duplicates and ordering have no effect. -/
def normalizedEventHolds (model : Model Value Exo graph) (state : Exo)
    (selected : ForcedValue Value graph) : Prop :=
  ∀ (x : Var) (args : (p : Var) → graph.parent p x → Term Value graph p) (a : Value x),
    selected (.mechanism x args) = some a →
    (normalizeProper selected (.mechanism x args)).eval model state = a

private theorem eval_normalizeProper_eq (model : Model Value Exo graph) (state : Exo)
    (selected : ForcedValue Value graph)
    (replacements : ∀ {x : Var} (term : Term Value graph x),
      (replaceForced selected term).eval model state = term.eval model state)
    {x : Var} (term : Term Value graph x) :
    (normalizeProper selected term).eval model state = term.eval model state := by
  cases term with
  | constant => rfl
  | mechanism x _ =>
    simp only [normalizeProper, Term.eval]
    apply congrArg (model.mechanism x state)
    funext p edge
    exact replacements _

private theorem eval_replaceForced_of_forced_eq (model : Model Value Exo graph) (state : Exo)
    (selected : ForcedValue Value graph)
    (forcedEq : ∀ {x : Var} (term : Term Value graph x) (a : Value x),
      selected term = some a → term.eval model state = a)
    {x : Var} (term : Term Value graph x) :
    (replaceForced selected term).eval model state = term.eval model state := by
  induction term with
  | constant => rfl
  | mechanism x _ ih =>
    simp only [replaceForced]
    split
    · rename_i a selectedEq
      exact (forcedEq _ a selectedEq).symm
    · simp only [Term.eval]
      apply congrArg (model.mechanism x state)
      funext p edge
      exact ih p edge

private theorem eval_replaceForced_of_normalized (model : Model Value Exo graph) (state : Exo)
    (selected : ForcedValue Value graph) (normal : normalizedEventHolds model state selected)
    {x : Var} (term : Term Value graph x) :
    (replaceForced selected term).eval model state = term.eval model state := by
  induction term with
  | constant => rfl
  | mechanism x args ih =>
    have proper : (normalizeProper selected (.mechanism x args)).eval model state =
        (Term.mechanism x args).eval model state := by
      simp only [normalizeProper, Term.eval]
      apply congrArg (model.mechanism x state)
      funext p edge
      exact ih p edge
    simp only [replaceForced]
    split
    · rename_i a selectedEq
      exact (normal x args a selectedEq).symm.trans proper
    · exact proper

/-- Evidence normalization preserves the event at each state in a fixed model. -/
theorem normalized_event_iff (model : Model Value Exo graph) (state : Exo)
    {atoms : List (TermAtom Value graph)} (consistent : ¬ Inconsistent atoms)
    (selected : ForcedValue Value graph) (correct : IsSelection atoms selected) :
    termEventHolds model state atoms ↔ normalizedEventHolds model state selected := by
  constructor
  · intro original
    have forcedEq : ∀ {x : Var} (term : Term Value graph x) (a : Value x),
        selected term = some a → term.eval model state = a :=
      fun term a eq => derives_eval_eq model state original ((correct term a).mp eq)
    intro x args a selectedEq
    rw [eval_normalizeProper_eq model state selected
      (eval_replaceForced_of_forced_eq model state selected forcedEq)]
    exact forcedEq (.mechanism x args) a selectedEq
  · intro normal atom mem
    rcases atom with ⟨x, term, a⟩
    have forced : Derives atoms term (.constant x a) := Derives.hypothesis ⟨x, term, a⟩ mem
    cases term with
    | constant x b =>
      exact forced_value_unique consistent
        (.refl (derives_appears forced).1) forced
    | mechanism x args =>
      have selectedEq := (correct (.mechanism x args) a).mpr forced
      have proper := eval_normalizeProper_eq model state selected
        (eval_replaceForced_of_normalized model state selected normal) (.mechanism x args)
      exact proper.symm.trans (normal x args a selectedEq)

noncomputable def normalFormHolds (model : Model Value Exo graph) (state : Exo)
    (atoms : List (TermAtom Value graph)) : Prop := by
  classical
  exact if Inconsistent atoms then False
    else normalizedEventHolds model state (chooseForcedValue atoms)

/-- The inconsistent branch denotes the empty event, and the consistent
branch uses the unique forced values. -/
theorem normal_form_event_iff (model : Model Value Exo graph) (state : Exo)
    (atoms : List (TermAtom Value graph)) :
    normalFormHolds model state atoms ↔ termEventHolds model state atoms := by
  unfold normalFormHolds
  split
  · rename_i inconsistent
    exact ⟨False.elim, not_holds_of_inconsistent model state inconsistent⟩
  · rename_i consistent
    exact (normalized_event_iff model state consistent (chooseForcedValue atoms)
      (chooseForcedValue_correct consistent)).symm

#print axioms derives_least
#print axioms derives_eval_eq
#print axioms not_holds_of_inconsistent
#print axioms forced_value_unique
#print axioms normalized_event_iff
#print axioms normal_form_event_iff

end CtfLean.Congruence
