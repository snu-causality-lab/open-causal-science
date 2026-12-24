import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedContextConflict

/-! When the earlier boundary tests pass, a failing prefix context
has a visible possible-parent input different from its parent's
retained output, or a visible input from outside the retained set. -/
namespace CtfLean.PAGUnnestedVisibleContextFailure

open WorldTerms BowDownward
open PAGUnnestedRetainedDiagram PAGUnnestedPrefixContexts PAGUnnestedContextConflict
open PAGRootedCompletion PAGVisibleColliderTransfer
open PAGParallelSharedBlocks (Blocks)

variable {V : Type} [Fintype V] {Value : V → Type} {n : Nat} {B : V → Type}
variable {plan : WorldPlan Value n} {atoms : List (WorldAtom Value n)} {blocks : Blocks plan B}
variable {reference : Diagram V}

private theorem offending_occurrence_is_visible_input {rank : BucketRank reference} {i : Nat}
    (boundary : BoundaryPass reference atoms blocks) {p : V} {term : Value p ⊕ B p}
    (used : RequiredTerm reference atoms blocks rank i p term)
    (invalid : ∀ hp : p ∈ Scope reference atoms blocks, term ≠ outputTerm p hp) :
    ∃ (x : V) (hx : x ∈ Scope reference atoms blocks),
      Cover reference (Scope reference atoms blocks) rank i x ∧
      possibleParent reference p x ∧ ¬ CircleEdge reference p x ∧ InvariantVisibility reference p x ∧
      ¬ MatchesOutput p x hx := by
  cases used with
  | output hx _ => exact (invalid hx rfl).elim
  | input hx inside edge noncircle =>
    have missing : ¬ MatchesOutput p _ hx := fun ⟨hp,same⟩ => invalid hp same
    have visible : InvariantVisibility reference p _ :=
      Classical.byContradiction (fun hidden => missing (boundary.invisible p _ hx edge hidden))
    exact ⟨_,hx,inside,edge,noncircle,visible,missing⟩

theorem failed_context_finds_visible_offending_input
    (unique : OnePerVariable atoms blocks (possibleParent reference)) (boundary : BoundaryPass reference atoms blocks)
    (rank : BucketRank reference) (count : Nat) (fallback : Valuation Value)
    (failure : ¬ ContextPass reference atoms blocks rank count) :
    ∃ (i : Nat) (p x : V) (hx : x ∈ Scope reference atoms blocks),
      i < count ∧ Cover reference (Scope reference atoms blocks) rank i x ∧
      possibleParent reference p x ∧ ¬ CircleEdge reference p x ∧ InvariantVisibility reference p x ∧
      ¬ MatchesOutput p x hx := by
  classical
  obtain ⟨i,p,a,term,before,literal,other,unequal⟩ :=
    failed_context_has_literal_conflict unique rank count fallback failure
  have existsBad : ∃ t, RequiredTerm reference atoms blocks rank i p t ∧
      ∀ hp : p ∈ Scope reference atoms blocks, t ≠ outputTerm p hp := by
    by_cases matchFound : ∃ hp : p ∈ Scope reference atoms blocks, (Sum.inl a : Value p ⊕ B p) = outputTerm p hp
    · obtain ⟨hp,equal⟩ := matchFound
      refine ⟨term,other,?_⟩
      intro hp' bad
      exact unequal (equal.trans bad.symm)
    · exact ⟨.inl a,literal,fun hp equal => matchFound ⟨hp,equal⟩⟩
  obtain ⟨t,used,mismatch⟩ := existsBad
  obtain ⟨x,hx,kept,edge,noncircle,visible,missing⟩ :=
    offending_occurrence_is_visible_input boundary used mismatch
  exact ⟨i,p,x,hx,before,kept,edge,noncircle,visible,missing⟩

#print axioms failed_context_finds_visible_offending_input

end CtfLean.PAGUnnestedVisibleContextFailure
