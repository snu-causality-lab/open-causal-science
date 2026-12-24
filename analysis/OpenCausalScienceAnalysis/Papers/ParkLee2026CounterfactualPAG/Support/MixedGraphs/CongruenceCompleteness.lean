import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.Congruence

/-!
# Distinct names and completeness of Evidence congruence

The class model separates any pair outside the closure. Distinct named values
embed injectively when the event is congruence-consistent. The concrete example
shows why this qualifier is needed for fixed-name entailment.
-/

namespace CtfLean.Congruence

open WorldTerms

section InconsistentExample

private abbrev ThreeValues (_ : Unit) := Fin 3

private def rootGraph : Graph Unit where
  parent := fun _ _ => False
  rank := fun _ => 0
  parentBefore := fun edge => False.elim edge

private def rootTerm : Term ThreeValues rootGraph () :=
  .mechanism () (fun _ edge => False.elim edge)

private def contradictoryAtoms : List (TermAtom ThreeValues rootGraph) :=
  [⟨(), rootTerm, 0⟩, ⟨(), rootTerm, 1⟩, ⟨(), .constant () 2, 2⟩]

private theorem contradictoryAtoms_inconsistent : Inconsistent contradictoryAtoms :=
  ⟨(), 0, 1, by decide,
    .trans (.symm (.hypothesis ⟨(), rootTerm, 0⟩ (by simp [contradictoryAtoms])))
      (.hypothesis ⟨(), rootTerm, 1⟩ (by simp [contradictoryAtoms]))⟩

private def color : {x : Unit} → Term ThreeValues rootGraph x → Bool
  | _, .constant _ a => a == 2
  | _, .mechanism _ _ => false

/-- Under fixed distinct names the inconsistent event entails every equality
vacuously. Its closure still separates the third name from the first. -/
theorem inconsistent_event_vacuous_entailment {Exo : Type}
    (model : Model ThreeValues Exo rootGraph) (state : Exo) :
    (termEventHolds model state contradictoryAtoms →
      (Term.constant (Value := ThreeValues) () (0 : Fin 3)).eval model state =
        (Term.constant (Value := ThreeValues) () (2 : Fin 3)).eval model state) ∧
    ¬ Derives contradictoryAtoms (.constant () 0) (.constant () 2) := by
  constructor
  · exact fun holds => False.elim (not_holds_of_inconsistent model state
      contradictoryAtoms_inconsistent holds)
  · intro eq
    have colorsEqual := derives_least (atoms := contradictoryAtoms)
      (fun left right => color left = color right) ?_ (fun _ => rfl)
      (fun eq => eq.symm) (fun first second => first.trans second) (fun _ _ _ => rfl) eq
    · cases colorsEqual
    · intro atom mem
      simp only [contradictoryAtoms, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> rfl

#print axioms inconsistent_event_vacuous_entailment

end InconsistentExample

namespace QuotientModel

universe u v

variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}
variable (atoms : List (TermAtom Value graph))

private theorem subterm_trans {r s t : Var}
    {root : Term Value graph r} {mid : Term Value graph s} {leaf : Term Value graph t}
    (upper : Subterm root mid) (lower : Subterm mid leaf) : Subterm root leaf := by
  induction upper with
  | root => exact lower
  | argument p edge _ ih => exact .argument p edge (ih lower)

theorem appears_argument {atoms : List (TermAtom Value graph)} {x : Var}
    {args : (p : Var) → graph.parent p x → Term Value graph p}
    (present : Appears atoms (.mechanism x args)) (p : Var) (edge : graph.parent p x) :
    Appears atoms (args p edge) := by
  obtain ⟨atom, mem, occurrence⟩ := present
  have lower : Subterm (.mechanism x args) (args p edge) := .argument p edge (.root _)
  exact ⟨atom, mem, occurrence.imp (subterm_trans · lower) (subterm_trans · lower)⟩

abbrev Carrier (x : Var) := {term : Term Value graph x // Appears atoms term}

def classSetoid (x : Var) : Setoid (Carrier atoms x) where
  r a b := Derives atoms a.val b.val
  iseqv := ⟨fun a => .refl a.property, Derives.symm, Derives.trans⟩

/-- The extra point is a default for parent tuples absent from the term set. -/
abbrev Domain (x : Var) := Option (Quotient (classSetoid atoms x))

def classValue {x : Var} {term : Term Value graph x} (present : Appears atoms term) :
    Domain atoms x :=
  some (Quotient.mk (classSetoid atoms x) ⟨term, present⟩)

theorem classValue_eq_iff {x : Var} {left right : Term Value graph x}
    (leftMem : Appears atoms left) (rightMem : Appears atoms right) :
    classValue atoms leftMem = classValue atoms rightMem ↔ Derives atoms left right :=
  ⟨fun equal => Quotient.exact (Option.some.inj equal), fun derived => congrArg some
    (Quotient.sound derived)⟩

noncomputable def namedValue (x : Var) (a : Value x) : Domain atoms x := by
  classical
  exact if present : Appears atoms (.constant x a) then classValue atoms present else none

theorem namedValue_eq_class {x : Var} {a : Value x}
    (present : Appears atoms (.constant x a)) :
    namedValue atoms x a = classValue atoms present := by
  unfold namedValue
  exact dite_eq_left present

theorem namedValue_injective (consistent : ¬ Inconsistent atoms) {x : Var} {a b : Value x}
    (leftMem : Appears atoms (.constant x a)) (rightMem : Appears atoms (.constant x b))
    (equal : namedValue atoms x a = namedValue atoms x b) : a = b := by
  rw [namedValue_eq_class atoms leftMem, namedValue_eq_class atoms rightMem] at equal
  exact forced_value_unique consistent (.refl leftMem)
    ((classValue_eq_iff atoms leftMem rightMem).mp equal)

/-- A mechanism term prescribes an output class for its tuple of parent classes. -/
def Fits {x : Var} (out : Carrier atoms x)
    (inputs : (p : Var) → graph.parent p x → Domain atoms p) : Prop :=
  ∃ (args : (p : Var) → graph.parent p x → Term Value graph p)
    (present : Appears atoms (.mechanism x args)),
    out.val = .mechanism x args ∧
      ∀ p edge, inputs p edge = classValue atoms (appears_argument present p edge)

private theorem fitting_class_unique {x : Var} {left right : Carrier atoms x}
    {inputs : (p : Var) → graph.parent p x → Domain atoms p}
    (leftFits : Fits atoms left inputs) (rightFits : Fits atoms right inputs) :
    classValue atoms left.property = classValue atoms right.property := by
  obtain ⟨leftArgs, leftMem, leftShape, leftValues⟩ := leftFits
  obtain ⟨rightArgs, rightMem, rightShape, rightValues⟩ := rightFits
  apply (classValue_eq_iff atoms left.property right.property).mpr
  rw [leftShape, rightShape]
  apply Derives.congr leftMem rightMem
  intro p edge
  exact (classValue_eq_iff atoms (appears_argument leftMem p edge)
    (appears_argument rightMem p edge)).mp ((leftValues p edge).symm.trans (rightValues p edge))

noncomputable def mechanism (x : Var) (inputs : (p : Var) → graph.parent p x → Domain atoms p) :
    Domain atoms x := by
  classical
  exact if present : ∃ out, Fits atoms out inputs
    then classValue atoms (Classical.choose present).property else none

private theorem mechanism_eq_class {x : Var} {out : Carrier atoms x}
    {inputs : (p : Var) → graph.parent p x → Domain atoms p} (fits : Fits atoms out inputs) :
    mechanism atoms x inputs = classValue atoms out.property := by
  unfold mechanism
  have existsFits : ∃ candidate, Fits atoms candidate inputs := ⟨out, fits⟩
  rw [dite_eq_left existsFits]
  exact fitting_class_unique atoms (Classical.choose_spec existsFits) fits

noncomputable def model : Model (Domain atoms) Unit graph where
  mechanism x _ inputs := mechanism atoms x inputs

/-- Reinterpret each literal by the value of its named class. -/
noncomputable def translate : {x : Var} → Term Value graph x → Term (Domain atoms) graph x
  | _, .constant x a => .constant x (namedValue atoms x a)
  | _, .mechanism x args => .mechanism x (fun p edge => translate (args p edge))

theorem eval_translate_eq_class {x : Var} (term : Term Value graph x)
    (present : Appears atoms term) :
    (translate atoms term).eval (model atoms) () = classValue atoms present := by
  induction term with
  | constant x a =>
    exact namedValue_eq_class atoms present
  | mechanism x args ih =>
    change mechanism atoms x (fun p edge => (translate atoms (args p edge)).eval (model atoms) ()) =
      classValue atoms present
    refine mechanism_eq_class atoms (out := ⟨.mechanism x args, present⟩) ?_
    exact ⟨args, present, rfl, fun p edge => ih p edge (appears_argument present p edge)⟩

noncomputable def translateAtom (atom : TermAtom Value graph) : TermAtom (Domain atoms) graph :=
  ⟨atom.var, translate atoms atom.term, namedValue atoms atom.var atom.value⟩

/-- The class model satisfies every original atom, allowing classes of named
values to coincide if the original event is inconsistent. -/
theorem translated_event_holds : termEventHolds (model atoms) () (atoms.map (translateAtom atoms)) := by
  intro image mem
  obtain ⟨atom, originalMem, rfl⟩ := List.mem_map.mp mem
  obtain ⟨leftMem, rightMem⟩ := derives_appears (.hypothesis atom originalMem)
  change (translate atoms atom.term).eval (model atoms) () = namedValue atoms atom.var atom.value
  rw [eval_translate_eq_class atoms atom.term leftMem, namedValue_eq_class atoms rightMem]
  exact (classValue_eq_iff atoms leftMem rightMem).mpr (.hypothesis atom originalMem)

/-- The single class model witnesses every nonderivable equation on the carrier. -/
theorem class_model_agrees_iff {x : Var} {left right : Term Value graph x}
    (leftMem : Appears atoms left) (rightMem : Appears atoms right) :
    (translate atoms left).eval (model atoms) () = (translate atoms right).eval (model atoms) () ↔
      Derives atoms left right := by
  rw [eval_translate_eq_class atoms left leftMem, eval_translate_eq_class atoms right rightMem]
  exact classValue_eq_iff atoms leftMem rightMem

/-- The model domain is finite whenever the subterms and named values of each
sort are finite, as in a finite graph with a finite event. -/
theorem finite_domain
    (carrierFinite : ∀ x, ∃ terms : List (Carrier atoms x), ∀ term, term ∈ terms) :
    ∀ x, ∃ values : List (Domain atoms x), ∀ value, value ∈ values := by
  intro x
  obtain ⟨terms, complete⟩ := carrierFinite x
  refine ⟨none :: terms.map (fun term => classValue atoms term.property), ?_⟩
  intro value
  cases value with
  | none => exact List.mem_cons_self
  | some q =>
    refine List.mem_cons_of_mem _ ?_
    induction q using Quotient.inductionOn with
    | _ term => exact List.mem_map.mpr ⟨term, complete term, rfl⟩

private abbrev SortedTerm := (x : Var) × Term Value graph x

open scoped Classical in
private noncomputable def subtermList (variables : List Var) :
    {x : Var} → Term Value graph x → List (SortedTerm (Value := Value) (graph := graph))
  | _, .constant x a => [⟨x, .constant x a⟩]
  | _, .mechanism x args =>
    ⟨x, .mechanism x args⟩ :: variables.flatMap (fun p =>
      if edge : graph.parent p x then subtermList variables (args p edge) else [])

private theorem mem_subtermList (variables : List Var) (all : ∀ x, x ∈ variables)
    {r x : Var} {root : Term Value graph r} {term : Term Value graph x}
    (occurs : Subterm root term) : ⟨x, term⟩ ∈ subtermList variables root := by
  induction occurs with
  | root root =>
    cases root <;> simp [subtermList]
  | argument p edge _ ih =>
    rw [subtermList]
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, all p, ?_⟩)
    simpa only [dite_eq_left edge] using ih

private noncomputable def eventSubtermList (variables : List Var) :
    List (SortedTerm (Value := Value) (graph := graph)) :=
  atoms.flatMap (fun atom =>
    subtermList variables atom.term ++ subtermList variables (.constant atom.var atom.value))

private noncomputable def toCarrier (x : Var)
    (term : SortedTerm (Value := Value) (graph := graph)) : Option (Carrier atoms x) := by
  classical
  exact if same : term.1 = x then
    let sorted : Term Value graph x := same ▸ term.2
    if present : Appears atoms sorted then some ⟨sorted, present⟩ else none
  else none

/-- Finite worlds use a finite variable set and a finite list of atoms. Those
two finiteness assumptions suffice to enumerate the subterms of each sort. -/
theorem finite_carrier (variables : List Var) (all : ∀ x, x ∈ variables) :
    ∀ x, ∃ terms : List (Carrier atoms x), ∀ term, term ∈ terms := by
  intro x
  refine ⟨(eventSubtermList atoms variables).filterMap (toCarrier atoms x), ?_⟩
  intro term
  refine List.mem_filterMap.mpr ⟨⟨x, term.val⟩, ?_, ?_⟩
  · obtain ⟨atom, mem, occurs | occurs⟩ := term.property
    · exact List.mem_flatMap.mpr
        ⟨atom, mem, List.mem_append_left _ (mem_subtermList variables all occurs)⟩
    · exact List.mem_flatMap.mpr
        ⟨atom, mem, List.mem_append_right _ (mem_subtermList variables all occurs)⟩
  · simp [toCarrier, term.property]

theorem finite_domain_on_finite_graph (variables : List Var) (all : ∀ x, x ∈ variables) :
    ∀ x, ∃ values : List (Domain atoms x), ∀ value, value ∈ values :=
  finite_domain atoms (finite_carrier atoms variables all)

#print axioms class_model_agrees_iff
#print axioms translated_event_holds
#print axioms namedValue_injective
#print axioms finite_domain_on_finite_graph

end QuotientModel

end CtfLean.Congruence
