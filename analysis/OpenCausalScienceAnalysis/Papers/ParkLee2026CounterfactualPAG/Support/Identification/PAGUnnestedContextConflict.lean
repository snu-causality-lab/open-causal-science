import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedPrefixContexts

/-! Test 3 fails exactly when two required occurrences at one coordinate
disagree. With one retained block per variable a conflict includes a
literal, because every free occurrence has retained provenance. -/
namespace CtfLean.PAGUnnestedContextConflict

open WorldTerms BowDownward
open PAGUnnestedNamedRefinement PAGUnnestedBlockRetention PAGUnnestedRetainedDiagram
open PAGUnnestedPrefixContexts PAGRootedCompletion
open PAGParallelSharedBlocks (Blocks)

variable {V : Type} [Fintype V] {Value : V → Type} {n : Nat} {B : V → Type}
variable {plan : WorldPlan Value n} {atoms : List (WorldAtom Value n)} {blocks : Blocks plan B}
variable {reference : Diagram V}

inductive RequiredTerm (reference : Diagram V) (atoms : List (WorldAtom Value n)) (blocks : Blocks plan B)
    (rank : BucketRank reference) (i : Nat) : (p : V) → (Value p ⊕ B p) → Prop
  | output {x} (hx : x ∈ Scope reference atoms blocks) :
      Cover reference (Scope reference atoms blocks) rank i x → RequiredTerm reference atoms blocks rank i x (outputTerm x hx)
  | input {p x} (hx : x ∈ Scope reference atoms blocks) :
      Cover reference (Scope reference atoms blocks) rank i x → possibleParent reference p x →
      ¬ CircleEdge reference p x → RequiredTerm reference atoms blocks rank i p (inputTerm p x hx)

theorem context_matches_iff (rank : BucketRank reference) (i : Nat) (terms : Terms Value B) :
    ContextMatches reference atoms blocks rank i terms ↔
      ∀ p t, RequiredTerm reference atoms blocks rank i p t → terms p = t := by
  constructor
  · rintro ⟨outputs,inputs⟩ p t chosen
    cases chosen with
    | output hx route => exact outputs p hx route
    | input hx route edge noncircle => exact inputs p _ hx route edge noncircle
  · intro matched
    exact ⟨fun x hx route => matched x _ (.output hx route),
      fun p _ hx route edge noncircle => matched p _ (.input hx route edge noncircle)⟩

theorem context_pass_iff_no_conflict (rank : BucketRank reference) (count : Nat) (fallback : Valuation Value) :
    ContextPass reference atoms blocks rank count ↔
      ∀ i < count, ∀ p (s t : Value p ⊕ B p),
        RequiredTerm reference atoms blocks rank i p s → RequiredTerm reference atoms blocks rank i p t → s = t := by
  classical
  constructor
  · intro passes i before p s t hs ht
    obtain ⟨terms,good⟩ := passes i before
    have all := (context_matches_iff rank i terms).mp good
    exact (all p s hs).symm.trans (all p t ht)
  · intro aligned i before
    let terms : Terms Value B := fun p =>
      if seen : ∃ t, RequiredTerm reference atoms blocks rank i p t then Classical.choose seen else .inl (fallback p)
    refine ⟨terms,(context_matches_iff rank i terms).mpr ?_⟩
    intro p t ht
    have seen : ∃ s, RequiredTerm reference atoms blocks rank i p s := ⟨t,ht⟩
    exact (dite_eq_left seen).trans (aligned i before p _ t (Classical.choose_spec seen) ht)

theorem required_free_term_is_retained {rank : BucketRank reference} {i : Nat} {p : V} {b : B p}
    (used : RequiredTerm reference atoms blocks rank i p (.inr b)) :
    Retained atoms blocks (possibleParent reference) p b := by
  generalize eq : (Sum.inr b : Value p ⊕ B p) = term at used
  cases used with
  | output hx _ =>
    have names := (free_output_identity eq.symm).1
    exact names ▸ selected_retained p hx
  | input hx _ edge _ =>
    exact .freeInput (selectedCopy _ hx) (selected_copy_retained _ hx) edge eq.symm

theorem failed_context_has_literal_conflict
    (unique : OnePerVariable atoms blocks (possibleParent reference))
    (rank : BucketRank reference) (count : Nat) (fallback : Valuation Value)
    (failure : ¬ ContextPass reference atoms blocks rank count) :
    ∃ (i : Nat) (p : V) (a : Value p) (t : Value p ⊕ B p),
      i < count ∧ RequiredTerm reference atoms blocks rank i p (.inl a) ∧
      RequiredTerm reference atoms blocks rank i p t ∧ (.inl a : Value p ⊕ B p) ≠ t := by
  classical
  by_contra noLiteral
  apply failure
  apply (context_pass_iff_no_conflict rank count fallback).mpr
  intro i before p s t hs ht
  cases s with
  | inl a =>
    by_contra wrong
    exact noLiteral ⟨i,p,a,t,before,hs,ht,wrong⟩
  | inr first =>
    cases t with
    | inl a =>
      by_contra wrong
      exact noLiteral ⟨i,p,a,.inr first,before,ht,hs,Ne.symm wrong⟩
    | inr second =>
      exact congrArg Sum.inr (unique p first second (required_free_term_is_retained hs)
        (required_free_term_is_retained ht))

#print axioms context_pass_iff_no_conflict
#print axioms failed_context_has_literal_conflict

end CtfLean.PAGUnnestedContextConflict
