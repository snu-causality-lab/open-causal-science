import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LoyalCompletionAncestry

/-! The invariant marks incident to circle pairs and the first new arrow
of a shortest directed route in a loyal completion. -/

namespace CtfLean.LoyalCirclePaths

open BowDownward LatentProjection MaximalProjectionCompletion
open LEGMarkEquivalence LoyalMAGCompletion InvariantMarkBalance InvariantUnshieldedColliders
open LoyalCompletionTriangles LoyalCompletionAncestry ShortestDirectedRoutes

variable {V : Type} {base circle : Diagram V}

private theorem adjacency_symm {g : Diagram V} {x y : V} (adj : GraphAdj g x y) : GraphAdj g y x := by
  rcases adj with direct | reverse | pair
  · exact .inr (.inl direct)
  · exact .inl reverse
  · exact .inr (.inr (pair.elim Or.inr Or.inl))

private theorem head_adjacency {g : Diagram V} {x y : V} (present : HeadInto g x y) : GraphAdj g x y :=
  present.elim Or.inl (fun e => .inr (.inr e))

private theorem circle_at_pair {x y : V} (marks : CirclePair base x y) : CircleAt base x y :=
  ⟨marks.2, fun tails => marks.1 (fun candidate mag equal => .inl (tails candidate mag equal))⟩

/-- The second clause of P1 follows directly from ancestralness and the
existence of a representative realizing a circle as a tail. -/
theorem invariant_arrow_circle_forbids_invariant_spouse (mag : BaseMAG base) {x y z : V}
    (arrow : InvariantTail base x y) (circleMark : CircleAt base y z)
    (adj : GraphAdj base y z)
    (reverse : InvariantHead base z x) : False := by
  obtain ⟨candidate, candidateMAG, equal, tail⟩ := circle_can_be_tail mag adj circleMark
  have xy := arrow candidate candidateMAG equal
  have reaches : Ancestor candidate.directed x z := .tail (.tail (.refl x) xy) tail
  rcases reverse candidate candidateMAG equal with back | spouses
  · exact candidateMAG.acyclic _ _ back reaches
  · exact (candidateMAG.ancestral _ _ spouses).2 reaches

/-- Zhang's Lemma 3.3.2(ii) for a single circle edge. The two invariant
heads of a spouse propagate together to the neighboring circle vertex. -/
theorem invariant_spouse_propagates_across_circle (mag : BaseMAG base)
    (balance : InvariantHeadBalance base) {a b c : V}
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (towardB : InvariantHead base a b) (towardA : InvariantHead base b a)
    (marks : CirclePair base b c) (edge : GraphAdj base b c) :
    InvariantHead base a c ∧ InvariantHead base c a := by
  have towardC := balance a b c ab bc ac towardB (circle_at_pair marks) edge
  refine ⟨towardC, ?_⟩
  apply Classical.byContradiction
  intro noSpouse
  have adjAC := head_adjacency (towardC base mag (fun _ _ _ _ _ _ => Iff.rfl))
  have noTail : ¬ InvariantTail base a c := by
    intro direct
    exact invariant_arrow_circle_forbids_invariant_spouse mag direct
      (circle_at_pair (x := c) (y := b) ⟨marks.2, marks.1⟩) (adjacency_symm edge) towardA
  have varies : CircleAt base a c := ⟨noSpouse, noTail⟩
  exact marks.1 (balance b a c ab.symm ac bc towardA varies adjAC)

private theorem adjacent_ancestor_arrow {g : Diagram V}
    (acyclic : Acyclic g)
    (ancestral : ∀ x y, Spouses g x y → ¬ Ancestor g.directed x y ∧ ¬ Ancestor g.directed y x)
    {x y : V} (adj : GraphAdj g x y) (reaches : Ancestor g.directed x y) : g.directed x y := by
  rcases adj with direct | reverse | pair
  · exact direct
  · exact (acyclic reverse reaches).elim
  · exact ((ancestral _ _ pair).1 reaches).elim

/-- A completed directed edge whose head was already invariant cannot
immediately precede a circle arrow on a shortest directed route. -/
theorem invariant_head_circle_arrow_shortcut (balance : InvariantHeadBalance base)
    (acyclic : Acyclic (completeWith base circle))
    (ancestral : ∀ x y, Spouses (completeWith base circle) x y →
      ¬ Ancestor (completeWith base circle).directed x y ∧
      ¬ Ancestor (completeWith base circle).directed y x)
    (sameSkeleton : ∀ x y, GraphAdj base x y ↔ GraphAdj (completeWith base circle) x y)
    (mag : BaseMAG base) {x y z : V}
    (first : (completeWith base circle).directed x y)
    (second : (completeWith base circle).directed y z)
    (fixed : InvariantHead base x y) (circleMarks : CirclePair base y z) :
    (completeWith base circle).directed x z := by
  have xy : x ≠ y := fun eq => acyclic first (eq ▸ .refl x)
  have yz : y ≠ z := fun eq => acyclic second (eq ▸ .refl y)
  have xz : x ≠ z := by
    intro eq
    subst z
    exact acyclic first (.tail (.refl _) second)
  have propagated := balance x y z xy yz xz fixed (circle_at_pair circleMarks) second.1
  have chord := head_adjacency (propagated base mag (fun _ _ _ _ _ _ => Iff.rfl))
  exact adjacent_ancestor_arrow acyclic ancestral ((sameSkeleton x z).mp chord)
    (.tail (.tail (.refl x) first) second)

#print axioms invariant_arrow_circle_forbids_invariant_spouse
#print axioms invariant_spouse_propagates_across_circle
#print axioms invariant_head_circle_arrow_shortcut

end CtfLean.LoyalCirclePaths
