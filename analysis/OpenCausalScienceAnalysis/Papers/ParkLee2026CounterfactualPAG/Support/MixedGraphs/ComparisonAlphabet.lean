import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ComparisonClassModel
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NamePreservingEmbeddings
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedAlphabet

/-! A class counterinterpretation fits every alphabet at least as large
as the finite class alphabet, with prescribed distinct names fixed. -/

namespace CtfLean.ComparisonAlphabet

open WorldTerms Congruence ComparisonCongruence ComparisonClassModel
open DomainExtension (Extension mapTerm)
open TaggedAlphabet (NamedValue)
open NamePreservingEmbeddings

universe u v w
variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}
variable (antecedent consequent : List (TermAtom Value graph))
variable {Alphabet : Var → Type w}

private noncomputable def classExtension
    (embed : (x : Var) → Domain antecedent consequent x ↪ Alphabet x) :
    Extension (Domain antecedent consequent) Alphabet := by
  classical
  let decode (x : Var) (a : Alphabet x) : Domain antecedent consequent x :=
    if present : ∃ c, embed x c = a then Classical.choose present else none
  refine ⟨decode, fun x => embed x, ?_⟩
  intro x c
  have present : ∃ other, embed x other = embed x c := ⟨c, rfl⟩
  change (if h : ∃ other, embed x other = embed x c then Classical.choose h else none) = c
  rw [dite_eq_left present]
  exact (embed x).injective (Classical.choose_spec present)

noncomputable def realizeClassModel
    (embed : (x : Var) → Domain antecedent consequent x ↪ Alphabet x) :
    Model Alphabet Unit graph where
  mechanism x _ row := embed x ((model antecedent consequent).mechanism x ()
    (fun p edge => (classExtension antecedent consequent embed).project p (row p edge)))

private theorem eval_realizeClassModel
    (names : (x : Var) → Value x → Alphabet x)
    (embed : (x : Var) → Domain antecedent consequent x ↪ Alphabet x)
    (preserves : ∀ x (a : Value x), Present antecedent consequent (.constant x a) →
      embed x (literal antecedent consequent x a) = names x a)
    {x : Var} (term : Term Value graph x) (present : Present antecedent consequent term) :
    (mapTerm names term).eval (realizeClassModel antecedent consequent embed) () =
      embed x ((mapTerm (literal antecedent consequent) term).eval (model antecedent consequent) ()) := by
  induction term with
  | constant x a => exact (preserves x a present).symm
  | mechanism x args ih =>
    simp only [mapTerm, Term.eval, realizeClassModel]
    apply congrArg (embed x)
    apply congrArg ((model antecedent consequent).mechanism x ())
    funext p edge
    change (classExtension antecedent consequent embed).project p
      ((mapTerm names (args p edge)).eval (realizeClassModel antecedent consequent embed) ()) = _
    rw [ih p edge (Congruence.QuotientModel.appears_argument present p edge)]
    exact (classExtension antecedent consequent embed).project_embed p _

theorem realizeClassModel_holds_iff
    (names : (x : Var) → Value x → Alphabet x)
    (embed : (x : Var) → Domain antecedent consequent x ↪ Alphabet x)
    (preserves : ∀ x (a : Value x), Present antecedent consequent (.constant x a) →
      embed x (literal antecedent consequent x a) = names x a)
    (event : List (TermAtom Value graph)) (onCarrier : ∀ atom ∈ event, atom ∈ antecedent ++ consequent) :
    termEventHolds (realizeClassModel antecedent consequent embed) () (event.map (renameAtom names)) ↔
      termEventHolds (model antecedent consequent) () (event.map (renameAtom (literal antecedent consequent))) := by
  constructor
  · intro holds image member
    obtain ⟨atom, original, rfl⟩ := List.mem_map.mp member
    have present := atom_sides_present antecedent consequent (onCarrier atom original)
    have equal := holds (renameAtom names atom) (List.mem_map.mpr ⟨atom, original, rfl⟩)
    change (mapTerm names atom.term).eval (realizeClassModel antecedent consequent embed) () =
      names atom.var atom.value at equal
    rw [eval_realizeClassModel antecedent consequent names embed preserves atom.term present.1,
      ← preserves _ _ present.2] at equal
    exact (embed atom.var).injective equal
  · intro holds image member
    obtain ⟨atom, original, rfl⟩ := List.mem_map.mp member
    have present := atom_sides_present antecedent consequent (onCarrier atom original)
    change (mapTerm names atom.term).eval (realizeClassModel antecedent consequent embed) () =
      names atom.var atom.value
    rw [eval_realizeClassModel antecedent consequent names embed preserves atom.term present.1,
      ← preserves _ _ present.2]
    exact congrArg (embed atom.var)
      (holds (renameAtom (literal antecedent consequent) atom) (List.mem_map.mpr ⟨atom, original, rfl⟩))

variable [Fintype Var]

private theorem variables_covered (x : Var) : x ∈ Finset.univ.toList :=
  Finset.mem_toList.mpr (Finset.mem_univ x)

noncomputable instance domainFintype (x : Var) : Fintype (Domain antecedent consequent x) := by
  classical
  let cover := finite_domain antecedent consequent Finset.univ.toList variables_covered x
  exact Fintype.ofList (Classical.choose cover) (Classical.choose_spec cover)

noncomputable def requiredAlphabetSize (x : Var) : ℕ :=
  Fintype.card (Domain antecedent consequent x)

variable [∀ x, Fintype (Value x)] [∀ x, Fintype (Alphabet x)]

/-- The counterinterpretation exists at each particular sufficiently large
finite alphabet, for any injective placement of the occurring names. -/
theorem separator_on_every_larger_alphabet
    (names : (x : Var) → Value x → Alphabet x)
    (injective : InjectiveOnNames antecedent consequent names)
    (room : ∀ x, requiredAlphabetSize antecedent consequent x ≤ Fintype.card (Alphabet x))
    (failure : ¬ ClosureEntails antecedent consequent) :
    ∃ counter : Model Alphabet Unit graph,
      termEventHolds counter () (antecedent.map (renameAtom names)) ∧
      ¬ termEventHolds counter () (consequent.map (renameAtom names)) := by
  obtain ⟨_, literalInjective, accepts, rejects⟩ :=
    finite_separator antecedent consequent Finset.univ.toList variables_covered failure
  let source (x : Var) : NamedValue (antecedent ++ consequent) x ↪ Domain antecedent consequent x :=
    ⟨fun a => literal antecedent consequent x a.val,
      fun {a b} eq => Subtype.ext (literalInjective x a.val b.val a.property b.property eq)⟩
  let target (x : Var) : NamedValue (antecedent ++ consequent) x ↪ Alphabet x :=
    ⟨fun a => names x a.val,
      fun {a b} eq => Subtype.ext (injective x a.val b.val a.property b.property eq)⟩
  have each x := exists_embedding_extending_names (source x) (target x) (room x)
  let embed (x : Var) : Domain antecedent consequent x ↪ Alphabet x := Classical.choose (each x)
  have preserves (x : Var) (a : Value x) (present : Present antecedent consequent (.constant x a)) :
      embed x (literal antecedent consequent x a) = names x a :=
    Classical.choose_spec (each x) ⟨a, present⟩
  refine ⟨realizeClassModel antecedent consequent embed, ?_, ?_⟩
  · exact (realizeClassModel_holds_iff antecedent consequent names embed preserves antecedent
      (fun _ member => List.mem_append_left _ member)).mpr accepts
  · intro holds
    exact rejects ((realizeClassModel_holds_iff antecedent consequent names embed preserves consequent
      (fun _ member => List.mem_append_right _ member)).mp holds)

theorem closureEntails_iff_semantics_above_bound
    (names : (x : Var) → Value x → Alphabet x)
    (injective : InjectiveOnNames antecedent consequent names)
    (room : ∀ x, requiredAlphabetSize antecedent consequent x ≤ Fintype.card (Alphabet x)) :
    ClosureEntails antecedent consequent ↔
      ∀ interpretation : Model Alphabet Unit graph,
        termEventHolds interpretation () (antecedent.map (renameAtom names)) →
        termEventHolds interpretation () (consequent.map (renameAtom names)) := by
  constructor
  · intro closure interpretation
    exact closureEntails_sound antecedent consequent names interpretation () injective closure
  · intro semantic
    by_contra failure
    obtain ⟨counter, accepts, rejects⟩ :=
      separator_on_every_larger_alphabet antecedent consequent names injective room failure
    exact rejects (semantic counter accepts)

#print axioms realizeClassModel_holds_iff
#print axioms separator_on_every_larger_alphabet
#print axioms closureEntails_iff_semantics_above_bound

end CtfLean.ComparisonAlphabet
