import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ComparisonCongruence
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedNormalizedSupport

/-! Normalize in the symbolic names before choosing an alphabet.
Interpretation of the resulting equations agrees pointwise on every alphabet. -/

namespace CtfLean.RenamedNormalization

open WorldTerms Congruence DomainExtension ComparisonCongruence TaggedNormalizedSupport

universe u v w s
variable {V : Type u} {Name : V → Type v} {Value : V → Type w} {Exo : Type s}
variable {graph : Graph V}

private theorem derivesOn_nil {atoms : List (TermAtom Name graph)}
    {x : V} {left right : Term Name graph x} (proof : Derives atoms left right) :
    DerivesOn atoms [] left right := by
  induction proof with
  | hypothesis atom member => exact .hypothesis atom member
  | refl member => exact .refl (by simpa [Present] using member)
  | symm _ ih => exact .symm ih
  | trans _ _ l r => exact .trans l r
  | congr left right _ args =>
    exact .congr (by simpa [Present] using left) (by simpa [Present] using right) args

theorem renamed_derives_eval_eq (names : ∀ x, Name x → Value x)
    (model : Model Value Exo graph) (state : Exo) {atoms : List (TermAtom Name graph)}
    (accepted : termEventHolds model state (atoms.map (renameAtom names)))
    {x : V} {left right : Term Name graph x} (proof : Derives atoms left right) :
    (mapTerm names left).eval model state = (mapTerm names right).eval model state :=
  eval_rename_of_derivesOn atoms [] names model state accepted (derivesOn_nil proof)

theorem inconsistent_renamed_event_impossible (names : ∀ x, Name x → Value x)
    (injective : ∀ x, Function.Injective (names x))
    (model : Model Value Exo graph) (state : Exo) {atoms : List (TermAtom Name graph)}
    (inconsistent : Inconsistent atoms) :
    ¬ termEventHolds model state (atoms.map (renameAtom names)) := by
  intro accepted
  obtain ⟨x, a, b, different, proof⟩ := inconsistent
  exact different (injective x (renamed_derives_eval_eq names model state accepted proof))

def RenamedNormalHolds (names : ∀ x, Name x → Value x)
    (model : Model Value Exo graph) (state : Exo) (selected : ForcedValue Name graph) : Prop :=
  ∀ (x : V) (args : (p : V) → graph.parent p x → Term Name graph p) (a : Name x),
    selected (.mechanism x args) = some a →
    (mapTerm names (normalizeProper selected (.mechanism x args))).eval model state = names x a

variable (names : ∀ x, Name x → Value x) (model : Model Value Exo graph) (state : Exo)
variable (selected : ForcedValue Name graph)

private theorem renamed_proper_eq
    (replaced : ∀ {x : V} (term : Term Name graph x),
      (mapTerm names (replaceForced selected term)).eval model state =
        (mapTerm names term).eval model state)
    (x : V) (args : (p : V) → graph.parent p x → Term Name graph p) :
    (mapTerm names (normalizeProper selected (.mechanism x args))).eval model state =
      (mapTerm names (.mechanism x args)).eval model state := by
  simp only [normalizeProper, mapTerm, Term.eval]
  apply congrArg (model.mechanism x state)
  funext p edge
  exact replaced (args p edge)

private theorem renamed_replace_eq
    (forced : ∀ (x : V) (args : (p : V) → graph.parent p x → Term Name graph p) (a : Name x),
      selected (.mechanism x args) = some a →
      (mapTerm names (.mechanism x args)).eval model state = names x a ∨
      (mapTerm names (normalizeProper selected (.mechanism x args))).eval model state = names x a)
    {x : V} (term : Term Name graph x) :
    (mapTerm names (replaceForced selected term)).eval model state =
      (mapTerm names term).eval model state := by
  induction term with
  | constant => rfl
  | mechanism x args ih =>
    have proper :
        (mapTerm names (normalizeProper selected (.mechanism x args))).eval model state =
          (mapTerm names (.mechanism x args)).eval model state := by
      simp only [normalizeProper, mapTerm, Term.eval]
      apply congrArg (model.mechanism x state)
      funext p edge
      exact ih p edge
    cases choice : selected (.mechanism x args) with
    | none =>
      simpa only [replaceForced, choice, normalizeProper] using proper
    | some a =>
      simp only [replaceForced, choice, mapTerm, Term.eval]
      exact (forced x args a choice).elim Eq.symm (fun agrees => agrees.symm.trans proper)

theorem renamed_normalized_event_iff {atoms : List (TermAtom Name graph)}
    (consistent : ¬ Inconsistent atoms) (selection : IsSelection atoms selected) :
    termEventHolds model state (atoms.map (renameAtom names)) ↔
      RenamedNormalHolds names model state selected := by
  constructor
  · intro accepted
    have forced (x : V) (args : (p : V) → graph.parent p x → Term Name graph p) (a : Name x)
        (choice : selected (.mechanism x args) = some a) :
        (mapTerm names (.mechanism x args)).eval model state = names x a :=
      renamed_derives_eval_eq names model state accepted ((selection _ a).mp choice)
    have replaces {x : V} (term : Term Name graph x) :
        (mapTerm names (replaceForced selected term)).eval model state =
        (mapTerm names term).eval model state :=
      renamed_replace_eq names model state selected (fun x args a choice =>
        Or.inl (forced x args a choice)) term
    intro x args a choice
    exact (renamed_proper_eq names model state selected replaces x args).trans (forced x args a choice)
  · intro normalized image present
    obtain ⟨atom, member, rfl⟩ := List.mem_map.mp present
    rcases atom with ⟨x, term, a⟩
    have proof : Derives atoms term (.constant x a) := .hypothesis ⟨x, term, a⟩ member
    cases term with
    | constant _ b =>
      have eq := forced_value_unique consistent (.refl (derives_appears proof).1) proof
      exact congrArg (names x) eq
    | mechanism x args =>
      have choice := (selection _ a).mpr proof
      have replaces {y : V} (term : Term Name graph y) :
          (mapTerm names (replaceForced selected term)).eval model state =
          (mapTerm names term).eval model state :=
        renamed_replace_eq names model state selected (fun y args a choice =>
          Or.inr (normalized y args a choice)) term
      exact (renamed_proper_eq names model state selected replaces x args).symm.trans
        (normalized x args a choice)

theorem usesMechanism_rename_iff (v : V) {x : V} (term : Term Name graph x) :
    UsesMechanism v (mapTerm names term) ↔ UsesMechanism v term := by
  induction term with
  | constant => exact Iff.rfl
  | mechanism x args ih =>
    simp only [mapTerm, UsesMechanism]
    constructor
    · rintro (root | ⟨p, edge, used⟩)
      · exact Or.inl root
      · exact Or.inr ⟨p, edge, (ih p edge).mp used⟩
    · rintro (root | ⟨p, edge, used⟩)
      · exact Or.inl root
      · exact Or.inr ⟨p, edge, (ih p edge).mpr used⟩

#print axioms inconsistent_renamed_event_impossible
#print axioms renamed_normalized_event_iff
#print axioms usesMechanism_rename_iff

end CtfLean.RenamedNormalization
