import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NormalizedAtomDAG

/-! Equal fully replaced terms in the original carrier lie in the same
original congruence class. A retained mechanism root cannot reappear below
another retained normalized root. -/

namespace CtfLean.ReplacementCongruence

open WorldTerms Congruence
open Congruence.QuotientModel (appears_argument)

universe u v
variable {V : Type u} {Name : V → Type v} {graph : Graph V}
variable {atoms : List (TermAtom Name graph)} {selected : ForcedValue Name graph}
local notation "nf" => replaceForced selected

private theorem args_eq_of_mechanism_eq {x : V}
    {left right : (p : V) → graph.parent p x → Term Name graph p}
    (same : Term.mechanism x left = .mechanism x right) : left = right := by
  injection same

theorem derives_of_replaced_eq (selection : IsSelection atoms selected)
    {x : V} (left : Term Name graph x) :
    ∀ (right : Term Name graph x), Appears atoms left → Appears atoms right →
    nf left = nf right → Derives atoms left right := by
  induction left with
  | constant x a =>
    intro right leftHere rightHere equal
    cases right with
    | constant x b =>
      change Term.constant (graph := graph) x a = .constant x b at equal
      rw [equal]
      exact .refl rightHere
    | mechanism x right =>
      cases h : selected (.mechanism x right) with
      | none => simp [replaceForced, h] at equal
      | some b =>
        have valueEq : Term.constant (graph := graph) x a = .constant x b := by
          simpa only [replaceForced, h] using equal
        rw [valueEq]
        exact .symm ((selection _ b).mp h)
  | mechanism x left ih =>
    intro right leftHere rightHere equal
    cases right with
    | constant x b =>
      cases h : selected (.mechanism x left) with
      | none => simp [replaceForced, h] at equal
      | some a =>
        have valueEq : Term.constant (graph := graph) x a = .constant x b := by
          simpa only [replaceForced, h] using equal
        rw [← valueEq]
        exact (selection _ a).mp h
    | mechanism x right =>
      cases hleft : selected (.mechanism x left) with
      | none =>
        cases hright : selected (.mechanism x right) with
        | none =>
          have normalized : Term.mechanism x (fun p edge => nf (left p edge)) =
              .mechanism x (fun p edge => nf (right p edge)) := by
            simpa only [replaceForced, hleft, hright] using equal
          have argEqual := args_eq_of_mechanism_eq normalized
          exact .congr leftHere rightHere (fun p edge =>
            ih p edge _ (appears_argument leftHere p edge) (appears_argument rightHere p edge)
              (congrFun (congrFun argEqual p) edge))
        | some b => simp [replaceForced, hleft, hright] at equal
      | some a =>
        cases hright : selected (.mechanism x right) with
        | none => simp [replaceForced, hleft, hright] at equal
        | some b =>
          have valueEq : Term.constant (graph := graph) x a = .constant x b := by
            simpa only [replaceForced, hleft, hright] using equal
          exact .trans ((selection _ a).mp hleft) (valueEq.symm ▸
            Derives.symm ((selection _ b).mp hright))

theorem derives_of_normalized_roots_eq (selection : IsSelection atoms selected)
    {x : V} (left right : (p : V) → graph.parent p x → Term Name graph p)
    (leftHere : Appears atoms (.mechanism x left)) (rightHere : Appears atoms (.mechanism x right))
    (same : normalizeProper selected (.mechanism x left) =
      normalizeProper selected (.mechanism x right)) :
    Derives atoms (.mechanism x left) (.mechanism x right) := by
  have args : (fun p edge => nf (left p edge)) = (fun p edge => nf (right p edge)) :=
    args_eq_of_mechanism_eq same
  exact .congr leftHere rightHere (fun p edge =>
    derives_of_replaced_eq selection (left p edge) (right p edge) (appears_argument leftHere p edge)
      (appears_argument rightHere p edge) (congrFun (congrFun args p) edge))

theorem normalized_root_value_unique (consistent : ¬ Inconsistent atoms)
    (selection : IsSelection atoms selected) {x : V}
    (left right : (p : V) → graph.parent p x → Term Name graph p) {a b : Name x}
    (leftForced : selected (.mechanism x left) = some a)
    (rightForced : selected (.mechanism x right) = some b)
    (same : normalizeProper selected (.mechanism x left) =
      normalizeProper selected (.mechanism x right)) :
    a = b := by
  have leftDerives := (selection _ a).mp leftForced
  have rightDerives := (selection _ b).mp rightForced
  have sources := derives_of_normalized_roots_eq selection left right
    (derives_appears leftDerives).1 (derives_appears rightDerives).1 same
  exact forced_value_unique consistent leftDerives (.trans sources rightDerives)

/-- Each retained equation comes from a forced mechanism in the original
carrier and uses its fully replaced arguments. -/
def RetainedEquation (normalized : List (TermAtom Name graph))
    (selected : ForcedValue Name graph) : Prop :=
  ∀ atom ∈ normalized, ∃ args : (p : V) → graph.parent p atom.var → Term Name graph p,
    selected (.mechanism atom.var args) = some atom.value ∧
      atom.term = normalizeProper selected (.mechanism atom.var args)

private def AvoidsRoot (normalized : List (TermAtom Name graph)) :
    {x : V} → Term Name graph x → Prop
  | _, .constant _ _ => True
  | _, .mechanism x args =>
    (∀ a, (⟨x, .mechanism x args, a⟩ : TermAtom Name graph) ∉ normalized) ∧
      ∀ p edge, AvoidsRoot normalized (args p edge)

private def ArgumentsAvoidRoot (normalized : List (TermAtom Name graph)) :
    {x : V} → Term Name graph x → Prop
  | _, .constant _ _ => True
  | _, .mechanism _ args => ∀ p edge, AvoidsRoot normalized (args p edge)

private theorem arguments_avoid_of_avoids {normalized : List (TermAtom Name graph)}
    {x : V} {term : Term Name graph x} :
    AvoidsRoot normalized term → ArgumentsAvoidRoot normalized term := by
  cases term with
  | constant => exact id
  | mechanism => exact And.right

private theorem avoidsRoot_of_subterm {normalized : List (TermAtom Name graph)}
    {x y : V} {root : Term Name graph x} {leaf : Term Name graph y} (sub : Subterm root leaf) :
    AvoidsRoot normalized root → AvoidsRoot normalized leaf := by
  induction sub with
  | root => exact id
  | argument p edge _ ih => exact fun clean => ih (clean.2 p edge)

private theorem arguments_avoid_of_subterm {normalized : List (TermAtom Name graph)}
    {x y : V} {root : Term Name graph x} {leaf : Term Name graph y} (sub : Subterm root leaf) :
    ArgumentsAvoidRoot normalized root → ArgumentsAvoidRoot normalized leaf := by
  cases sub with
  | root => exact id
  | argument p edge lower =>
    intro clean
    exact arguments_avoid_of_avoids (avoidsRoot_of_subterm lower (clean p edge))

private theorem replaced_avoidsRoot {normalized : List (TermAtom Name graph)}
    (selection : IsSelection atoms selected) (retained : RetainedEquation normalized selected)
    {x : V} (term : Term Name graph x) :
    Appears atoms term → AvoidsRoot normalized (nf term) := by
  induction term with
  | constant => exact fun _ => trivial
  | mechanism x args ih =>
    intro present
    cases chosen : selected (.mechanism x args) with
    | some a =>
      rw [replaceForced, chosen]
      trivial
    | none =>
      rw [replaceForced, chosen]
      constructor
      · intro a member
        obtain ⟨other, forced, same⟩ := retained _ member
        have otherDerives := (selection _ a).mp forced
        have back := derives_of_normalized_roots_eq selection args other present
          (derives_appears otherDerives).1 same
        have forces : selected (.mechanism x args) = some a :=
          (selection _ a).mpr (.trans back otherDerives)
        rw [chosen] at forces
        cases forces
      · exact fun p edge => ih p edge (appears_argument present p edge)

/-- Forced proper subterms are absent even when the replacement constructs
a new syntax tree coinciding with a retained mechanism root. -/
theorem no_queried_argument {normalized : List (TermAtom Name graph)}
    (selection : IsSelection atoms selected) (retained : RetainedEquation normalized selected) :
    NormalizedAtomDAG.NoQueriedArgument normalized := by
  intro x node p edge child same a queried
  obtain ⟨atom, member, inside | inside⟩ := node.property
  · obtain ⟨original, forced, rootEq⟩ := retained atom member
    have originalAppears := (derives_appears ((selection _ atom.value).mp forced)).1
    have cleanRoot : ArgumentsAvoidRoot normalized atom.term := by
      rw [rootEq]
      exact fun parent input => replaced_avoidsRoot selection retained (original parent input)
        (appears_argument originalAppears parent input)
    have cleanChild : AvoidsRoot normalized (node.val p edge) :=
      arguments_avoid_of_subterm inside cleanRoot p edge
    rw [same] at cleanChild
    exact cleanChild.1 a queried
  · cases inside

#print axioms derives_of_replaced_eq
#print axioms no_queried_argument

end CtfLean.ReplacementCongruence
