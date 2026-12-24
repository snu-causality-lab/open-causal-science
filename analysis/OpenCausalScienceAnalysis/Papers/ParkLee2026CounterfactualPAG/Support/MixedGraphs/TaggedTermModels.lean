import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CongruenceCompleteness

/-! Two copies of every unnamed congruence class and one error value per
variable give the response-table recombination used in the tags argument. -/

namespace CtfLean.TaggedTermModels

open WorldTerms Congruence
open CtfLean.Congruence.QuotientModel (Carrier classSetoid appears_argument classValue classValue_eq_iff)

universe u v
variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}
variable (atoms : List (TermAtom Value graph))

abbrev Class (x : Var) := Quotient (classSetoid atoms x)

def termClass {x : Var} {term : Term Value graph x} (present : Appears atoms term) : Class atoms x :=
  Quotient.mk (classSetoid atoms x) ⟨term, present⟩

def Named {x : Var} (c : Class atoms x) : Prop :=
  ∃ (value : Value x) (present : Appears atoms (.constant x value)), c = termClass atoms present

abbrev Tagged (x : Var) :=
  Option {q : Class atoms x × Option Bool // Named atoms q.1 ↔ q.2 = none}

/-- Named classes keep their common value. Each other class has a tagged
copy for each of the two cross-model labels. -/
noncomputable def stamp {x : Var} (q : Class atoms x) (color : Bool) : Tagged atoms x := by
  classical
  exact if named : Named atoms q then some ⟨(q, none), ⟨fun _ => rfl, fun _ => named⟩⟩
    else some ⟨(q, some color), ⟨fun n => False.elim (named n), fun impossible => by cases impossible⟩⟩

theorem stamp_ne_error {x : Var} (q : Class atoms x) (color : Bool) :
    stamp atoms q color ≠ none := by
  unfold stamp
  split <;> intro eq <;> cases eq

theorem stamp_class_eq {x : Var} {q r : Class atoms x} {color label : Bool}
    (same : stamp atoms q color = stamp atoms r label) : q = r := by
  unfold stamp at same
  split at same <;> split at same <;>
    exact congrArg (fun a => a.val.1) (Option.some.inj same)

theorem stamp_of_named {x : Var} {q : Class atoms x} (named : Named atoms q) (a b : Bool) :
    stamp atoms q a = stamp atoms q b := by
  simp only [stamp, dite_eq_left named]

theorem stamp_color_eq_of_unnamed {x : Var} {q r : Class atoms x} {a b : Bool}
    (unnamed : ¬ Named atoms q) (same : stamp atoms q a = stamp atoms r b) : a = b := by
  have sameClass := stamp_class_eq atoms same
  subst r
  simp only [stamp, dite_eq_right unnamed] at same
  exact Option.some.inj (congrArg (fun z => z.val.2) (Option.some.inj same))

theorem termClass_eq_iff {x : Var} {left right : Term Value graph x}
    (leftMem : Appears atoms left) (rightMem : Appears atoms right) :
    termClass atoms leftMem = termClass atoms rightMem ↔ Derives atoms left right := by
  exact ⟨fun same => (classValue_eq_iff atoms leftMem rightMem).mp (congrArg some same),
    fun derived => Option.some.inj ((classValue_eq_iff atoms leftMem rightMem).mpr derived)⟩

theorem named_iff_forced {x : Var} {term : Term Value graph x} (present : Appears atoms term) :
    Named atoms (termClass atoms present) ↔ ∃ value, Derives atoms term (.constant x value) := by
  constructor
  · rintro ⟨value, appears, same⟩
    exact ⟨value, (termClass_eq_iff atoms present appears).mp same⟩
  · rintro ⟨value, derives⟩
    have appears := (derives_appears derives).2
    exact ⟨value, appears, (termClass_eq_iff atoms present appears).mpr derives⟩

noncomputable def literal (x : Var) (value : Value x) : Tagged atoms x := by
  classical
  exact if present : Appears atoms (.constant x value) then stamp atoms (termClass atoms present) false else none

theorem literal_as_stamp {x : Var} {value : Value x}
    (present : Appears atoms (.constant x value)) (tag : Bool) :
    literal atoms x value = stamp atoms (termClass atoms present) tag := by
  simp only [literal, dite_eq_left present]
  exact stamp_of_named atoms ⟨value, present, rfl⟩ false tag

theorem literal_ne_error {x : Var} {value : Value x} (present : Appears atoms (.constant x value)) :
    literal atoms x value ≠ none :=
  fun eq => stamp_ne_error atoms _ false ((literal_as_stamp atoms present false).symm.trans eq)

def TaggedFits {x : Var} (tag : Bool) (out : Carrier atoms x)
    (inputs : (p : Var) → graph.parent p x → Tagged atoms p) : Prop :=
  ∃ (args : (p : Var) → graph.parent p x → Term Value graph p)
    (present : Appears atoms (.mechanism x args)),
    out.val = .mechanism x args ∧
      ∀ p edge, inputs p edge = stamp atoms (termClass atoms (appears_argument present p edge)) tag

private theorem fit_output_unique {x : Var} {tag : Bool} {left right : Carrier atoms x}
    {inputs : (p : Var) → graph.parent p x → Tagged atoms p}
    (leftFits : TaggedFits atoms tag left inputs) (rightFits : TaggedFits atoms tag right inputs) :
    termClass atoms left.property = termClass atoms right.property := by
  obtain ⟨leftArgs, leftMem, leftShape, leftValues⟩ := leftFits
  obtain ⟨rightArgs, rightMem, rightShape, rightValues⟩ := rightFits
  apply (termClass_eq_iff atoms left.property right.property).2
  rw [leftShape, rightShape]
  apply Derives.congr leftMem rightMem
  intro p edge
  exact (termClass_eq_iff atoms (appears_argument leftMem p edge) (appears_argument rightMem p edge)).mp
    (stamp_class_eq atoms ((leftValues p edge).symm.trans (rightValues p edge)))

noncomputable def mechanismFor (labeling : Var → Bool) (x : Var)
    (inputs : (p : Var) → graph.parent p x → Tagged atoms p) : Tagged atoms x := by
  classical
  exact if fit : ∃ out, TaggedFits atoms (labeling x) out inputs
    then stamp atoms (termClass atoms (Classical.choose fit).property) (labeling x) else none

theorem mechanismFor_fits (labeling : Var → Bool) {x : Var} {out : Carrier atoms x}
    {inputs : (p : Var) → graph.parent p x → Tagged atoms p}
    (fit : TaggedFits atoms (labeling x) out inputs) :
    mechanismFor atoms labeling x inputs = stamp atoms (termClass atoms out.property) (labeling x) := by
  unfold mechanismFor
  let present : ∃ other, TaggedFits atoms (labeling x) other inputs := ⟨out, fit⟩
  rw [dite_eq_left present, fit_output_unique atoms (Classical.choose_spec present) fit]

theorem mechanismFor_error_of_rejected_row (labeling : Var → Bool) {x : Var}
    (inputs : (p : Var) → graph.parent p x → Tagged atoms p)
    (bad : ∃ p edge, ∀ q, inputs p edge ≠ stamp atoms q (labeling x)) :
    mechanismFor atoms labeling x inputs = none := by
  obtain ⟨p, edge, impossible⟩ := bad
  have noFit : ¬∃ out, TaggedFits atoms (labeling x) out inputs := by
    rintro ⟨out, args, present, _, weights⟩
    exact impossible _ (weights p edge)
  simp only [mechanismFor, dite_eq_right noFit]

noncomputable def modelFor (labeling : Var → Bool) : Model (Tagged atoms) Unit graph where
  mechanism x _ inputs := mechanismFor atoms labeling x inputs

noncomputable def translate : {x : Var} → Term Value graph x → Term (Tagged atoms) graph x
  | _, .constant x value => .constant x (literal atoms x value)
  | _, .mechanism x args => .mechanism x (fun p edge => translate (args p edge))

/-- A single color assignment gives every carrier term its prescribed
class. The literal values themselves are independent of the color. -/
theorem eval_single_color {x : Var} (color : Bool) (term : Term Value graph x)
    (present : Appears atoms term) :
    (translate atoms term).eval (modelFor atoms (fun _ => color)) () =
      stamp atoms (termClass atoms present) color := by
  induction term with
  | constant x value => exact literal_as_stamp atoms present color
  | mechanism x args ih =>
    change mechanismFor atoms (fun _ => color) x
      (fun p edge => (translate atoms (args p edge)).eval (modelFor atoms (fun _ => color)) ()) =
        stamp atoms (termClass atoms present) color
    exact mechanismFor_fits atoms _ (out := ⟨.mechanism x args, present⟩)
      ⟨args, present, rfl, fun p edge => ih p edge (appears_argument present p edge)⟩

/-- Forced terms are replaced by literals, so only the surviving equation
symbols must carry the indicated color. -/
def Uniform (selected : ForcedValue Value graph) (labeling : Var → Bool) (color : Bool) :
    {x : Var} → Term Value graph x → Prop
  | _, .constant _ _ => True
  | _, .mechanism x args =>
    (∃ value, selected (.mechanism x args) = some value) ∨
      (labeling x = color ∧ ∀ p edge, Uniform selected labeling color (args p edge))

theorem uniform_single_color (selected : ForcedValue Value graph) (color : Bool)
    {x : Var} (term : Term Value graph x) : Uniform selected (fun _ => color) color term := by
  induction term with
  | constant => trivial
  | mechanism _ _ ih => exact Or.inr ⟨rfl, ih⟩

/-- Replacing forced subterms preserves the intended class under a uniform
color. A mixed or wrong-color subterm cannot match a row of that color. -/
theorem eval_replacement_colors (selected : ForcedValue Value graph)
    (selection : IsSelection atoms selected) (labeling : Var → Bool)
    {x : Var} (term : Term Value graph x) (present : Appears atoms term) :
    let output := (translate atoms (replaceForced selected term)).eval (modelFor atoms labeling) ()
    (∀ color, Uniform selected labeling color term → output = stamp atoms (termClass atoms present) color) ∧
      ∀ color, ¬ Uniform selected labeling color term → ∀ q, output ≠ stamp atoms q color := by
  classical
  induction term with
  | constant x a =>
    exact ⟨fun color _ => literal_as_stamp atoms present color, fun _ no _ => (no trivial).elim⟩
  | mechanism x args ih =>
    let root := Term.mechanism x args
    let output := (translate atoms (replaceForced selected root)).eval (modelFor atoms labeling) ()
    change (∀ color, Uniform selected labeling color root → output = stamp atoms (termClass atoms present) color) ∧
      ∀ color, ¬ Uniform selected labeling color root → ∀ q, output ≠ stamp atoms q color
    cases chosen : selected root with
    | some value =>
      have forced := (selection root value).mp chosen
      have namedPresent := (derives_appears forced).2
      have sameClass := (termClass_eq_iff atoms present namedPresent).mpr forced
      constructor
      · intro color _
        have evalLiteral : output = literal atoms x value := by
          simp only [output, root, replaceForced, show selected (.mechanism x args) = some value from chosen,
            translate, Term.eval]
        exact evalLiteral.trans ((literal_as_stamp atoms namedPresent color).trans
          (congrArg (fun c => stamp atoms c color) sameClass.symm))
      · intro _ opposite _
        exact (opposite (Or.inl ⟨value, chosen⟩)).elim
    | none =>
      have unselected : ¬ ∃ value, selected root = some value := by simp [chosen]
      have unnamed : ¬ Named atoms (termClass atoms present) := by
        intro named
        obtain ⟨a, forced⟩ := (named_iff_forced atoms present).mp named
        exact unselected ⟨a, (selection root a).mpr forced⟩
      have rewritten : output = mechanismFor atoms labeling x
          (fun p edge => (translate atoms (replaceForced selected (args p edge))).eval (modelFor atoms labeling) ()) := by
        simp only [output, root, replaceForced, show selected (.mechanism x args) = none from chosen,
          translate, Term.eval, modelFor]
      by_cases children : ∀ p edge, Uniform selected labeling (labeling x) (args p edge)
      · have fitted : output = stamp atoms (termClass atoms present) (labeling x) := by
          rw [rewritten]
          exact mechanismFor_fits atoms labeling (out := ⟨root, present⟩)
            ⟨args, present, rfl, fun p edge =>
              (ih p edge (appears_argument present p edge)).1 _ (children p edge)⟩
        constructor
        · intro color same
          have rootColor : labeling x = color := (same.resolve_left unselected).1
          rw [fitted, rootColor]
        · intro color mixed q eq
          have rootColor := stamp_color_eq_of_unnamed atoms unnamed (fitted.symm.trans eq)
          exact mixed (Or.inr ⟨rootColor, rootColor ▸ children⟩)
      · obtain ⟨p, edge, notChild⟩ : ∃ p edge, ¬ Uniform selected labeling (labeling x) (args p edge) := by
          apply Classical.byContradiction
          intro none
          apply children
          intro p edge
          exact Classical.byContradiction fun h => none ⟨p, edge, h⟩
        have error : output = none := by
          rw [rewritten]
          apply mechanismFor_error_of_rejected_row
          exact ⟨p, edge, (ih p edge (appears_argument present p edge)).2 _ notChild⟩
        constructor
        · intro color same
          obtain ⟨rootColor, each⟩ := same.resolve_left unselected
          exact (notChild (rootColor.symm ▸ each p edge)).elim
        · intro color _ q eq
          exact stamp_ne_error atoms q color (eq.symm.trans error)

/-- A retained root uses its own tag even when the root class is forced.
Any child with a surviving symbol of the other color makes its row fail. -/
theorem normalized_root_error_of_mixed_colors (selected : ForcedValue Value graph)
    (selection : IsSelection atoms selected) (labeling : Var → Bool)
    {x : Var} (args : (p : Var) → graph.parent p x → Term Value graph p)
    (present : Appears atoms (.mechanism x args))
    (mixed : ∃ p edge, ¬ Uniform selected labeling (labeling x) (args p edge)) :
    (translate atoms (normalizeProper selected (.mechanism x args))).eval (modelFor atoms labeling) () =
      none := by
  obtain ⟨p, edge, bad⟩ := mixed
  change mechanismFor atoms labeling x
    (fun p edge => (translate atoms (replaceForced selected (args p edge))).eval
      (modelFor atoms labeling) ()) = none
  apply mechanismFor_error_of_rejected_row
  exact ⟨p, edge, (eval_replacement_colors atoms selected selection labeling
    (args p edge) (appears_argument present p edge)).2 _ bad⟩

noncomputable def translateAtom (atom : TermAtom Value graph) : TermAtom (Tagged atoms) graph :=
  ⟨atom.var, translate atoms atom.term, literal atoms atom.var atom.value⟩

theorem single_color_satisfies (color : Bool) :
    termEventHolds (modelFor atoms (fun _ => color)) () (atoms.map (translateAtom atoms)) := by
  intro compiled inList
  obtain ⟨atom, member, rfl⟩ := List.mem_map.mp inList
  have derivation := Derives.hypothesis atom member
  obtain ⟨termPresent, namedPresent⟩ := derives_appears derivation
  have sameClass := (termClass_eq_iff atoms termPresent namedPresent).mpr derivation
  change (translate atoms atom.term).eval (modelFor atoms (fun _ => color)) () =
    literal atoms atom.var atom.value
  rw [eval_single_color atoms color atom.term termPresent, literal_as_stamp atoms namedPresent color, sameClass]

private theorem eval_derives_tagged {model : Model (Tagged atoms) Unit graph}
    (holds : termEventHolds model () (atoms.map (translateAtom atoms))) {x : Var}
    {left right : Term Value graph x} (derives : Derives atoms left right) :
    (translate atoms left).eval model () = (translate atoms right).eval model () := by
  induction derives with
  | hypothesis atom member =>
    exact holds (translateAtom atoms atom) (List.mem_map.mpr ⟨atom, member, rfl⟩)
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ first next => exact first.trans next
  | congr _ _ _ ih =>
    simp only [translate, Term.eval]
    apply congrArg (model.mechanism _ ())
    funext p edge
    exact ih p edge

private theorem eval_replacement_under_event (selected : ForcedValue Value graph)
    (selection : IsSelection atoms selected) {model : Model (Tagged atoms) Unit graph}
    (holds : termEventHolds model () (atoms.map (translateAtom atoms))) {x : Var}
    (term : Term Value graph x) :
    (translate atoms (replaceForced selected term)).eval model () = (translate atoms term).eval model () := by
  induction term with
  | constant => rfl
  | mechanism x args ih =>
    simp only [replaceForced]
    split
    · rename_i value selectedEq
      exact (eval_derives_tagged atoms holds ((selection (.mechanism x args) value).mp selectedEq)).symm
    · simp only [translate, Term.eval]
      apply congrArg (model.mechanism x ())
      funext p edge
      exact ih p edge

/-- A mixed tagged row in a retained forced equation falsifies the original
event after translation. Uniform rows satisfy it by `single_color_satisfies`. -/
theorem mixed_colors_falsify_event (selected : ForcedValue Value graph)
    (selection : IsSelection atoms selected) (labeling : Var → Bool)
    {x : Var} (args : (p : Var) → graph.parent p x → Term Value graph p) (value : Value x)
    (forced : selected (.mechanism x args) = some value)
    (mixed : ∃ p edge, ¬ Uniform selected labeling (labeling x) (args p edge)) :
    ¬ termEventHolds (modelFor atoms labeling) () (atoms.map (translateAtom atoms)) := by
  intro holds
  have derives := (selection (.mechanism x args) value).mp forced
  obtain ⟨rootPresent, namedPresent⟩ := derives_appears derives
  have normalized_eq :
      (translate atoms (normalizeProper selected (.mechanism x args))).eval (modelFor atoms labeling) () =
        literal atoms x value := by
    have proper :
        (translate atoms (normalizeProper selected (.mechanism x args))).eval (modelFor atoms labeling) () =
          (translate atoms (.mechanism x args)).eval (modelFor atoms labeling) () := by
      simp only [normalizeProper, translate, Term.eval]
      apply congrArg ((modelFor atoms labeling).mechanism x ())
      funext p edge
      exact eval_replacement_under_event atoms selected selection holds (args p edge)
    exact proper.trans (eval_derives_tagged atoms holds derives)
  rw [normalized_root_error_of_mixed_colors atoms selected selection labeling args rootPresent mixed] at normalized_eq
  exact literal_ne_error atoms namedPresent normalized_eq.symm

#print axioms eval_replacement_colors
#print axioms single_color_satisfies
#print axioms mixed_colors_falsify_event
#print axioms stamp_color_eq_of_unnamed
#print axioms mechanismFor_error_of_rejected_row
#print axioms eval_single_color

end CtfLean.TaggedTermModels
