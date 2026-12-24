import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedAlphabet

/-! Realize the tagged carrier inside each finite alphabet with enough
space for all unnamed colors and the error value. -/

namespace CtfLean.TaggedAlphabet

open WorldTerms Congruence TaggedTermModels

universe u v w

variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}
variable (atoms : List (TermAtom Value graph))
variable [Fintype Var] [∀ x, Fintype (Value x)]

/-- The already assigned names keep their values. Only the colors and
the error point are allocated to the complement of those names. -/
theorem exists_alphabetEmbedding (consistent : ¬ Inconsistent atoms) (x : Var)
    {Alphabet : Type w} [Fintype Alphabet] (names : NamedValue atoms x ↪ Alphabet)
    (room : namedValueCount atoms x + 2 * unnamedClassCount atoms x + 1 ≤ Fintype.card Alphabet) :
    ∃ embed : Tagged atoms x ↪ Alphabet,
      ∀ a : NamedValue atoms x, embed (literal atoms x a.val) = names a := by
  classical
  let used : Alphabet → Prop := (· ∈ Set.range (names : NamedValue atoms x → Alphabet))
  let _ : Fintype {a : Alphabet // used a} := Fintype.ofFinite _
  let _ : Fintype {a : Alphabet // ¬ used a} := Fintype.ofFinite _
  let assigned := Equiv.ofInjective (names : NamedValue atoms x → Alphabet) names.injective
  let splitAlphabet := Equiv.sumCompl used
  have count :=
    Fintype.card_congr splitAlphabet
  rw [Fintype.card_sum] at count
  have assignedCount : namedValueCount atoms x = Fintype.card {a : Alphabet // used a} :=
    Fintype.card_congr assigned
  have freshSize := card_freshTag atoms x
  have freshRoom : Fintype.card (FreshTag atoms x) ≤ Fintype.card {a : Alphabet // ¬ used a} := by
    omega
  let fresh : FreshTag atoms x ↪ {a : Alphabet // ¬ used a} :=
    Classical.choice (Function.Embedding.nonempty_of_card_le freshRoom)
  let complete := assigned.toEmbedding.sumMap fresh
  refine ⟨(taggedParts atoms consistent x).toEmbedding.trans
    (complete.trans splitAlphabet.toEmbedding), ?_⟩
  intro a
  change splitAlphabet (complete (taggedParts atoms consistent x (literal atoms x a.val))) = names a
  rw [taggedParts_literal]
  rfl

/-- A single dependent embedding over all vertices fixes every original
named value in its own alphabet. -/
theorem exists_actualAlphabetEmbeddings (consistent : ¬ Inconsistent atoms)
    (room : ∀ x, namedValueCount atoms x + 2 * unnamedClassCount atoms x + 1 ≤ Fintype.card (Value x)) :
    ∃ embed : (x : Var) → Tagged atoms x ↪ Value x,
      ∀ x (a : Value x), Appears atoms (.constant x a) → embed x (literal atoms x a) = a := by
  have each x := exists_alphabetEmbedding atoms consistent x
    (Function.Embedding.subtype (fun a : Value x => Appears atoms (.constant x a))) (room x)
  exact ⟨fun x => Classical.choose (each x), fun x a appears =>
    Classical.choose_spec (each x) ⟨a, appears⟩⟩

#print axioms exists_alphabetEmbedding
#print axioms exists_actualAlphabetEmbeddings

end CtfLean.TaggedAlphabet
