import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CongruenceCompleteness
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.DomainExtension

/-! For ground entailment, both events contribute terms to the carrier.
Only the antecedent contributes equations to the closure. -/

namespace CtfLean.ComparisonCongruence

open WorldTerms Congruence
open DomainExtension (mapTerm)

universe u v w e
variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}
variable (antecedent consequent : List (TermAtom Value graph))

abbrev Present {x : Var} (term : Term Value graph x) : Prop :=
  Appears (antecedent ++ consequent) term

inductive DerivesOn : {x : Var} → Term Value graph x → Term Value graph x → Prop where
  | hypothesis (atom : TermAtom Value graph) (member : atom ∈ antecedent) :
      DerivesOn atom.term (.constant atom.var atom.value)
  | refl {x : Var} {term : Term Value graph x} (present : Present antecedent consequent term) :
      DerivesOn term term
  | symm {x : Var} {left right : Term Value graph x} :
      DerivesOn left right → DerivesOn right left
  | trans {x : Var} {left middle right : Term Value graph x} :
      DerivesOn left middle → DerivesOn middle right → DerivesOn left right
  | congr {x : Var} {left right : (p : Var) → graph.parent p x → Term Value graph p}
      (leftPresent : Present antecedent consequent (.mechanism x left))
      (rightPresent : Present antecedent consequent (.mechanism x right))
      (arguments : ∀ p edge, DerivesOn (left p edge) (right p edge)) :
      DerivesOn (.mechanism x left) (.mechanism x right)

theorem atom_sides_present {atom : TermAtom Value graph} (member : atom ∈ antecedent ++ consequent) :
    Present antecedent consequent atom.term ∧
      Present antecedent consequent (.constant atom.var atom.value) :=
  ⟨⟨atom, member, .inl (.root _)⟩, ⟨atom, member, .inr (.root _)⟩⟩

theorem derivesOn_present {x : Var} {left right : Term Value graph x}
    (derives : DerivesOn antecedent consequent left right) :
    Present antecedent consequent left ∧ Present antecedent consequent right := by
  induction derives with
  | hypothesis atom member =>
    exact atom_sides_present antecedent consequent (List.mem_append_left consequent member)
  | refl present => exact ⟨present, present⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ first second => exact ⟨first.1, second.2⟩
  | congr left right _ _ => exact ⟨left, right⟩

/-- This is the least sorted equivalence relation on the joint carrier
that includes the antecedent atoms and respects mechanism applications. -/
theorem derivesOn_least
    (R : {x : Var} → Term Value graph x → Term Value graph x → Prop)
    (assumptions : ∀ atom ∈ antecedent, R atom.term (.constant atom.var atom.value))
    (reflexivity : ∀ {x : Var} {term : Term Value graph x}, Present antecedent consequent term → R term term)
    (symmetry : ∀ {x : Var} {left right : Term Value graph x}, R left right → R right left)
    (transitivity : ∀ {x : Var} {left middle right : Term Value graph x}, R left middle → R middle right → R left right)
    (congruence : ∀ {x : Var} {left right : (p : Var) → graph.parent p x → Term Value graph p},
      Present antecedent consequent (.mechanism x left) → Present antecedent consequent (.mechanism x right) →
      (∀ p edge, R (left p edge) (right p edge)) → R (.mechanism x left) (.mechanism x right))
    {x : Var} {left right : Term Value graph x} (derives : DerivesOn antecedent consequent left right) :
    R left right := by
  induction derives with
  | hypothesis atom member => exact assumptions atom member
  | refl present => exact reflexivity present
  | symm _ ih => exact symmetry ih
  | trans _ _ first second => exact transitivity first second
  | congr left right _ ih => exact congruence left right ih

def InconsistentOn : Prop :=
  ∃ (x : Var) (a b : Value x), a ≠ b ∧ DerivesOn antecedent consequent (.constant x a) (.constant x b)

def ClosureEntails : Prop :=
  InconsistentOn antecedent consequent ∨
    ∀ atom ∈ consequent, DerivesOn antecedent consequent atom.term (.constant atom.var atom.value)

variable {Alphabet : Var → Type w}
variable (names : (x : Var) → Value x → Alphabet x)

def renameAtom (atom : TermAtom Value graph) : TermAtom Alphabet graph :=
  ⟨atom.var, mapTerm names atom.term, names atom.var atom.value⟩

def InjectiveOnNames : Prop :=
  ∀ x (a b : Value x), Present antecedent consequent (.constant x a) →
    Present antecedent consequent (.constant x b) → names x a = names x b → a = b

theorem eval_rename_of_derivesOn {Exo : Type e} (model : Model Alphabet Exo graph) (state : Exo)
    (accepts : termEventHolds model state (antecedent.map (renameAtom names)))
    {x : Var} {left right : Term Value graph x} (derives : DerivesOn antecedent consequent left right) :
    (mapTerm names left).eval model state = (mapTerm names right).eval model state := by
  induction derives with
  | hypothesis atom member =>
    exact accepts (renameAtom names atom) (List.mem_map.mpr ⟨atom, member, rfl⟩)
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ first second => exact first.trans second
  | congr _ _ _ ih =>
    simp only [mapTerm, Term.eval]
    apply congrArg (model.mechanism _ state)
    funext p edge
    exact ih p edge

theorem closureEntails_sound {Exo : Type e} (model : Model Alphabet Exo graph) (state : Exo)
    (preservesNames : InjectiveOnNames antecedent consequent names)
    (entailed : ClosureEntails antecedent consequent) :
    termEventHolds model state (antecedent.map (renameAtom names)) →
      termEventHolds model state (consequent.map (renameAtom names)) := by
  intro accepts
  rcases entailed with ⟨x, a, b, different, derives⟩ | each
  · have present := derivesOn_present antecedent consequent derives
    exact (different (preservesNames x a b present.1 present.2
      (eval_rename_of_derivesOn antecedent consequent names model state accepts derives))).elim
  · intro image member
    obtain ⟨atom, originalMem, rfl⟩ := List.mem_map.mp member
    exact eval_rename_of_derivesOn antecedent consequent names model state accepts (each atom originalMem)

#print axioms derivesOn_least
#print axioms closureEntails_sound

end CtfLean.ComparisonCongruence
