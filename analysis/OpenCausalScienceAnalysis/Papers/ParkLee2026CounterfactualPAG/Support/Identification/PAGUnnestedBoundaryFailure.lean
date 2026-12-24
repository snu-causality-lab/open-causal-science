import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedPrefixContexts

/-! Tests 1–2 fail only at a concrete unmatched invisible input.
The whole-bucket condition follows from the same slot equalities. -/
namespace CtfLean.PAGUnnestedBoundaryFailure

open WorldTerms BowDownward LatentProjection IntrinsicSinks LoyalMAGCompletion
open PAGUnnestedRetainedDiagram PAGUnnestedPrefixContexts PAGRootedCompletion
open PAGVisibleColliderTransfer PAGSemanticCircleBuckets
open PAGParallelSharedBlocks (Blocks resolveInput)
open PAGOneValueFeasibility (OneValue)

variable {V : Type} [Fintype V] {Value : V → Type} {B : V → Type} {n : Nat}
variable {plan : WorldPlan Value n} {atoms : List (WorldAtom Value n)} {blocks : Blocks plan B}
variable {reference : Diagram V}

omit [Fintype V] in
private theorem circle_is_invisible_possible {p x : V} (edge : CircleEdge reference p x) :
    possibleParent reference p x ∧ ¬ InvariantVisibility reference p x :=
  ⟨⟨edge.1,edge.2.2⟩,fun visible => edge.2.1 (fun c m e => .inl (visible.1 c m e))⟩

omit [Fintype V] in
private theorem circle_reverse {p x : V} (circle : CircleEdge reference p x) : CircleEdge reference x p :=
  ⟨circle.1.elim (fun forward => .inr (.inl forward))
    (fun other => other.elim Or.inl (fun both => .inr (.inr (both.elim Or.inr Or.inl)))),
    circle.2.2,circle.2.1⟩

theorem all_invisible_matches_imply_boundary
    (matching : ∀ p x (hx : x ∈ Scope reference atoms blocks), possibleParent reference p x →
      ¬ InvariantVisibility reference p x → MatchesOutput p x hx) :
    BoundaryPass reference atoms blocks := by
  have circleMatch (p x : V) (hx : x ∈ Scope reference atoms blocks) (edge : CircleEdge reference p x) :
      MatchesOutput p x hx :=
    matching p x hx (circle_is_invisible_possible edge).1 (circle_is_invisible_possible edge).2
  refine ⟨?_,matching,circleMatch⟩
  intro p q starts same
  have route := Quotient.exact same
  induction route with
  | refl => exact starts
  | @tail mid last previous edge ih =>
    exact (circleMatch last mid (ih (Quotient.sound previous)) (circle_reverse edge)).choose

/-- The failing input is an actual hard constant in the selected
representative and is distinct from every requested output of its
variable. No claim about the existence of the later failure diagram is
needed for this structural implication. -/
theorem failing_boundary_has_hard_input
    (unique : OnePerVariable atoms blocks (possibleParent reference))
    (one : OneValue atoms) (untouched : ∀ atom ∈ atoms, plan atom.world atom.var = .unassigned)
    (failure : ¬ BoundaryPass reference atoms blocks) :
    ∃ (p x : V) (hx : x ∈ Scope reference atoms blocks) (a : Value p), possibleParent reference p x ∧
      ¬ InvariantVisibility reference p x ∧ ¬ MatchesOutput p x hx ∧
      resolveInput plan (selectedCopy x hx).val p = .inl a ∧
      ∀ world, (⟨world,p,a⟩ : WorldAtom Value n) ∉ atoms := by
  classical
  by_contra absent
  apply failure
  apply all_invisible_matches_imply_boundary
  intro p x hx edge hidden
  by_contra mismatch
  obtain ⟨a,hard,unmatched⟩ := mismatch_requires_unmatched_hard unique one untouched hx edge mismatch
  exact absent ⟨p,x,hx,a,edge,hidden,mismatch,hard,unmatched⟩

#print axioms all_invisible_matches_imply_boundary
#print axioms failing_boundary_has_hard_input

end CtfLean.PAGUnnestedBoundaryFailure
