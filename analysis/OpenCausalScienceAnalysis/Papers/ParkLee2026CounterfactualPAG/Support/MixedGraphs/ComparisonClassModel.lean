import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ComparisonCongruence

/-! The class interpretation separates every nonderivable equality on
the joint carrier, with distinct occurring names kept distinct. -/

namespace CtfLean.ComparisonClassModel

open WorldTerms Congruence ComparisonCongruence
open DomainExtension (mapTerm)
open Congruence.QuotientModel (Carrier appears_argument finite_carrier)

universe u v
variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}
variable (antecedent consequent : List (TermAtom Value graph))

local notation "Joint" => antecedent ++ consequent

def classSetoid (x : Var) : Setoid (Carrier Joint x) where
  r a b := DerivesOn antecedent consequent a.val b.val
  iseqv := ⟨fun a => .refl a.property, DerivesOn.symm, DerivesOn.trans⟩

abbrev Domain (x : Var) := Option (Quotient (classSetoid antecedent consequent x))

def classValue {x : Var} {term : Term Value graph x} (present : Present antecedent consequent term) :
    Domain antecedent consequent x :=
  some (Quotient.mk (classSetoid antecedent consequent x) ⟨term, present⟩)

theorem classValue_eq_iff {x : Var} {left right : Term Value graph x}
    (leftPresent : Present antecedent consequent left) (rightPresent : Present antecedent consequent right) :
    classValue antecedent consequent leftPresent = classValue antecedent consequent rightPresent ↔
      DerivesOn antecedent consequent left right :=
  ⟨fun same => Quotient.exact (Option.some.inj same), fun derives => congrArg some (Quotient.sound derives)⟩

noncomputable def literal (x : Var) (a : Value x) : Domain antecedent consequent x := by
  classical
  exact if present : Present antecedent consequent (.constant x a)
    then classValue antecedent consequent present else none

theorem literal_eq_class {x : Var} {a : Value x} (present : Present antecedent consequent (.constant x a)) :
    literal antecedent consequent x a = classValue antecedent consequent present := by
  unfold literal
  exact dite_eq_left present

theorem literal_injective_on_names (consistent : ¬ InconsistentOn antecedent consequent) :
    InjectiveOnNames antecedent consequent (literal antecedent consequent) := by
  intro x a b aPresent bPresent equal
  apply Classical.byContradiction
  intro distinct
  apply consistent
  rw [literal_eq_class antecedent consequent aPresent, literal_eq_class antecedent consequent bPresent] at equal
  exact ⟨x, a, b, distinct, (classValue_eq_iff antecedent consequent aPresent bPresent).mp equal⟩

private def Fits {x : Var} (row : (p : Var) → graph.parent p x → Domain antecedent consequent p)
    (out : Carrier Joint x) : Prop :=
  ∃ (args : (p : Var) → graph.parent p x → Term Value graph p)
    (present : Present antecedent consequent (.mechanism x args)),
    out.val = .mechanism x args ∧
    ∀ p edge, row p edge = classValue antecedent consequent (appears_argument present p edge)

private theorem fitting_values_equal {x : Var} {left right : Carrier Joint x}
    {row : (p : Var) → graph.parent p x → Domain antecedent consequent p}
    (leftFits : Fits antecedent consequent row left) (rightFits : Fits antecedent consequent row right) :
    classValue antecedent consequent left.property = classValue antecedent consequent right.property := by
  obtain ⟨leftArgs, leftPresent, leftShape, leftValues⟩ := leftFits
  obtain ⟨rightArgs, rightPresent, rightShape, rightValues⟩ := rightFits
  apply (classValue_eq_iff antecedent consequent left.property right.property).mpr
  rw [leftShape, rightShape]
  apply DerivesOn.congr leftPresent rightPresent
  intro p edge
  exact (classValue_eq_iff antecedent consequent (appears_argument leftPresent p edge)
    (appears_argument rightPresent p edge)).mp ((leftValues p edge).symm.trans (rightValues p edge))

private noncomputable def mechanism (x : Var)
    (row : (p : Var) → graph.parent p x → Domain antecedent consequent p) :
    Domain antecedent consequent x := by
  classical
  exact if existsFit : ∃ out, Fits antecedent consequent row out
    then classValue antecedent consequent (Classical.choose existsFit).property else none

private theorem mechanism_eq_class {x : Var} {out : Carrier Joint x}
    {row : (p : Var) → graph.parent p x → Domain antecedent consequent p}
    (fit : Fits antecedent consequent row out) :
    mechanism antecedent consequent x row = classValue antecedent consequent out.property := by
  unfold mechanism
  have existsFit : ∃ out, Fits antecedent consequent row out := ⟨out, fit⟩
  rw [dite_eq_left existsFit]
  exact fitting_values_equal antecedent consequent (Classical.choose_spec existsFit) fit

noncomputable def model : Model (Domain antecedent consequent) Unit graph where
  mechanism x _ row := mechanism antecedent consequent x row

theorem eval_eq_class {x : Var} (term : Term Value graph x)
    (present : Present antecedent consequent term) :
    (mapTerm (literal antecedent consequent) term).eval (model antecedent consequent) () =
      classValue antecedent consequent present := by
  induction term with
  | constant x a => exact literal_eq_class antecedent consequent present
  | mechanism x args ih =>
    change mechanism antecedent consequent x (fun p edge =>
      (mapTerm (literal antecedent consequent) (args p edge)).eval (model antecedent consequent) ()) = _
    exact mechanism_eq_class antecedent consequent (out := ⟨.mechanism x args, present⟩)
      ⟨args, present, rfl, fun p edge => ih p edge (appears_argument present p edge)⟩

theorem model_agrees_iff {x : Var} {left right : Term Value graph x}
    (leftPresent : Present antecedent consequent left) (rightPresent : Present antecedent consequent right) :
    (mapTerm (literal antecedent consequent) left).eval (model antecedent consequent) () =
      (mapTerm (literal antecedent consequent) right).eval (model antecedent consequent) () ↔
      DerivesOn antecedent consequent left right := by
  rw [eval_eq_class antecedent consequent left leftPresent, eval_eq_class antecedent consequent right rightPresent]
  exact classValue_eq_iff antecedent consequent leftPresent rightPresent

theorem model_holds_iff (event : List (TermAtom Value graph))
    (included : ∀ atom ∈ event, atom ∈ antecedent ++ consequent) :
    termEventHolds (model antecedent consequent) () (event.map (renameAtom (literal antecedent consequent))) ↔
      ∀ atom ∈ event, DerivesOn antecedent consequent atom.term (.constant atom.var atom.value) := by
  constructor
  · intro holds atom member
    have present := atom_sides_present antecedent consequent (included atom member)
    exact (model_agrees_iff antecedent consequent present.1 present.2).mp
      (holds (renameAtom (literal antecedent consequent) atom) (List.mem_map.mpr ⟨atom, member, rfl⟩))
  · intro each image member
    obtain ⟨atom, original, rfl⟩ := List.mem_map.mp member
    have present := atom_sides_present antecedent consequent (included atom original)
    exact (model_agrees_iff antecedent consequent present.1 present.2).mpr (each atom original)

theorem finite_domain (variables : List Var) (all : ∀ x, x ∈ variables) :
    ∀ x, ∃ values : List (Domain antecedent consequent x), ∀ value, value ∈ values := by
  intro x
  obtain ⟨terms, complete⟩ := finite_carrier Joint variables all x
  refine ⟨none :: terms.map (fun term => classValue antecedent consequent term.property), ?_⟩
  intro value
  cases value with
  | none => exact List.mem_cons_self
  | some q =>
    refine List.mem_cons_of_mem _ ?_
    induction q using Quotient.inductionOn with
    | _ term => exact List.mem_map.mpr ⟨term, complete term, rfl⟩

/-- Failure of the closure test gives one finite interpretation over the
same mechanism symbols. Its literal map is injective on all names of both
queries. It satisfies the antecedent and falsifies the consequent. -/
theorem finite_separator (variables : List Var) (all : ∀ x, x ∈ variables)
    (failure : ¬ ClosureEntails antecedent consequent) :
    (∀ x, ∃ values : List (Domain antecedent consequent x), ∀ value, value ∈ values) ∧
      InjectiveOnNames antecedent consequent (literal antecedent consequent) ∧
      termEventHolds (model antecedent consequent) ()
        (antecedent.map (renameAtom (literal antecedent consequent))) ∧
      ¬ termEventHolds (model antecedent consequent) ()
        (consequent.map (renameAtom (literal antecedent consequent))) := by
  refine ⟨finite_domain antecedent consequent variables all,
    literal_injective_on_names antecedent consequent (fun bad => failure (.inl bad)), ?_, ?_⟩
  · exact (model_holds_iff antecedent consequent antecedent (fun _ mem => List.mem_append_left _ mem)).mpr
      (fun atom mem => .hypothesis atom mem)
  · intro holds
    exact failure (.inr ((model_holds_iff antecedent consequent consequent
      (fun _ mem => List.mem_append_right _ mem)).mp holds))

/-- The one-direction closure test characterizes entailment over finite
interpretations preserving the two events' occurring names. -/
theorem closureEntails_iff_finite_semantics (variables : List Var) (all : ∀ x, x ∈ variables) :
    ClosureEntails antecedent consequent ↔
      ∀ (Alphabet : Var → Type (max u v)),
        (∀ x, ∃ values : List (Alphabet x), ∀ value, value ∈ values) →
        ∀ (names : (x : Var) → Value x → Alphabet x),
          InjectiveOnNames antecedent consequent names →
          ∀ interpretation : Model Alphabet Unit graph,
            termEventHolds interpretation () (antecedent.map (renameAtom names)) →
            termEventHolds interpretation () (consequent.map (renameAtom names)) := by
  constructor
  · intro closure Alphabet _ names injective interpretation
    exact closureEntails_sound antecedent consequent names interpretation () injective closure
  · intro semantic
    apply Classical.byContradiction
    intro failed
    obtain ⟨finite, names, accepts, rejects⟩ := finite_separator antecedent consequent variables all failed
    exact rejects (semantic _ finite _ names _ accepts)

#print axioms model_agrees_iff
#print axioms finite_separator
#print axioms closureEntails_iff_finite_semantics

end CtfLean.ComparisonClassModel
