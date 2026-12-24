import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedTermModels
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Set

/-! Cardinality of the two-color alphabet used by a finite Evidence term event. -/

namespace CtfLean.TaggedAlphabet

open WorldTerms Congruence TaggedTermModels
open Congruence.QuotientModel (Carrier classSetoid finite_carrier)

universe u v w

variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}
variable (atoms : List (TermAtom Value graph))

abbrev NamedValue (x : Var) := {a : Value x // Appears atoms (.constant x a)}

abbrev NamedClass (x : Var) := {c : Class atoms x // Named atoms c}

abbrev UnnamedClass (x : Var) := {c : Class atoms x // ¬ Named atoms c}

abbrev FreshTag (x : Var) := Option (UnnamedClass atoms x × Bool)

def nameClass (x : Var) (a : NamedValue atoms x) : NamedClass atoms x :=
  ⟨termClass atoms a.property, ⟨a.val, a.property, rfl⟩⟩

theorem nameClass_bijective (consistent : ¬ Inconsistent atoms) (x : Var) :
    Function.Bijective (nameClass atoms x) := by
  constructor
  · intro a b same
    apply Subtype.ext
    have equalClass := congrArg Subtype.val same
    exact forced_value_unique consistent (.refl a.property)
      ((termClass_eq_iff atoms a.property b.property).mp equalClass)
  · intro c
    obtain ⟨a, appears, equalClass⟩ := c.property
    exact ⟨⟨a, appears⟩, Subtype.ext equalClass.symm⟩

noncomputable def namesEquiv (consistent : ¬ Inconsistent atoms) (x : Var) :
    NamedValue atoms x ≃ NamedClass atoms x :=
  Equiv.ofBijective (nameClass atoms x) (nameClass_bijective atoms consistent x)

private def tagParts (x : Var) : Tagged atoms x → NamedClass atoms x ⊕ FreshTag atoms x
  | none => .inr none
  | some ⟨(c, none), valid⟩ => .inl ⟨c, valid.mpr rfl⟩
  | some ⟨(c, some color), valid⟩ =>
      .inr (some (⟨c, fun named => by cases valid.mp named⟩, color))

private def tagOfParts (x : Var) : NamedClass atoms x ⊕ FreshTag atoms x → Tagged atoms x
  | .inl c => some ⟨(c.val, none), ⟨fun _ => rfl, fun _ => c.property⟩⟩
  | .inr none => none
  | .inr (some (c, color)) =>
      some ⟨(c.val, some color), ⟨fun named => (c.property named).elim, fun impossible => by cases impossible⟩⟩

def taggedClassParts (x : Var) : Tagged atoms x ≃ NamedClass atoms x ⊕ FreshTag atoms x where
  toFun := tagParts atoms x
  invFun := tagOfParts atoms x
  left_inv := by
    rintro (_ | ⟨⟨c, tag⟩, valid⟩)
    · rfl
    · cases tag <;> rfl
  right_inv := by
    rintro (c | (_ | ⟨c, color⟩)) <;> rfl

/-- A tagged value is either an actual name, an unnamed class and color,
or the default error represented by the empty fresh tag. -/
noncomputable def taggedParts (consistent : ¬ Inconsistent atoms) (x : Var) :
    Tagged atoms x ≃ NamedValue atoms x ⊕ FreshTag atoms x :=
  (taggedClassParts atoms x).trans ((namesEquiv atoms consistent x).symm.sumCongr (Equiv.refl _))

@[simp]
theorem taggedParts_literal (consistent : ¬ Inconsistent atoms) {x : Var}
    (a : NamedValue atoms x) :
    taggedParts atoms consistent x (literal atoms x a.val) = .inl a := by
  rw [literal_as_stamp atoms a.property false]
  have named : Named atoms (termClass atoms a.property) := ⟨a.val, a.property, rfl⟩
  rw [stamp, dite_eq_left named]
  change Sum.inl ((namesEquiv atoms consistent x).symm (namesEquiv atoms consistent x a)) = .inl a
  rw [Equiv.symm_apply_apply]

section Cardinalities

variable [Fintype Var] [∀ x, Fintype (Value x)]

noncomputable instance classFintype (x : Var) : Fintype (Class atoms x) := by
  classical
  let cover := finite_carrier atoms Finset.univ.toList (fun p => Finset.mem_toList.mpr (Finset.mem_univ p)) x
  letI : Fintype (Carrier atoms x) := Fintype.ofList (Classical.choose cover) (Classical.choose_spec cover)
  exact Fintype.ofSurjective (Quotient.mk (classSetoid atoms x)) Quotient.mk_surjective

noncomputable instance namedValueFintype (x : Var) : Fintype (NamedValue atoms x) :=
  Fintype.ofFinite _

noncomputable instance namedClassFintype (x : Var) : Fintype (NamedClass atoms x) :=
  Fintype.ofFinite _

noncomputable instance unnamedClassFintype (x : Var) : Fintype (UnnamedClass atoms x) :=
  Fintype.ofFinite _

noncomputable instance taggedFintype (x : Var) : Fintype (Tagged atoms x) :=
  Fintype.ofEquiv _ (taggedClassParts atoms x).symm

noncomputable def namedValueCount (x : Var) : ℕ :=
  Fintype.card (NamedValue atoms x)

noncomputable def unnamedClassCount (x : Var) : ℕ :=
  Fintype.card (UnnamedClass atoms x)

omit [∀ x, Fintype (Value x)] in
theorem card_freshTag (x : Var) :
    Fintype.card (FreshTag atoms x) = 2 * unnamedClassCount atoms x + 1 := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, unnamedClassCount, Nat.mul_comm]

/-- The carrier used in the paper has exactly one point per actual name,
two per unnamed congruence class, and one error point. -/
theorem card_tagged (consistent : ¬ Inconsistent atoms) (x : Var) :
    Fintype.card (Tagged atoms x) = namedValueCount atoms x + 2 * unnamedClassCount atoms x + 1 := by
  calc
    _ = Fintype.card (NamedValue atoms x ⊕ FreshTag atoms x) :=
      Fintype.card_congr (taggedParts atoms consistent x)
    _ = _ := by rw [Fintype.card_sum, card_freshTag, namedValueCount, Nat.add_assoc]

end Cardinalities

#print axioms nameClass_bijective
#print axioms taggedParts_literal
#print axioms card_tagged

end CtfLean.TaggedAlphabet
