import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvariantMarkBalance

/-! The unshielded-collider case of Zhang's head-propagation property. -/

namespace CtfLean.P1UnshieldedSupport

open BowDownward LatentProjection MSeparation LEGMarkSelection LEGMarkEquivalence
open LoyalMAGCompletion InvariantMarkBalance InvariantUnshieldedColliders

variable {V : Type} {base : Diagram V}

private theorem adjacency_symm {g : Diagram V} {x y : V} (adj : GraphAdj g x y) : GraphAdj g y x := by
  rcases adj with direct | reverse | pair
  · exact .inr (.inl direct)
  · exact .inl reverse
  · exact .inr (.inr (pair.elim Or.inr Or.inl))

private theorem tail_of_absent_head {g : Diagram V} {x y : V}
    (adj : GraphAdj g x y) (absent : ¬ HeadInto g y x) : g.directed x y := by
  rcases adj with direct | reverse | pair
  · exact direct
  · exact (absent (.inl reverse)).elim
  · exact (absent (.inr (pair.elim Or.inr Or.inl))).elim

private theorem one_tail_propagates_head {g : Diagram V} (mag : BaseMAG g) {x y z : V}
    (first : g.directed x y) (next : HeadInto g y z) (chord : GraphAdj g x z) : HeadInto g x z := by
  rcases chord with direct | reverse | pair
  · exact .inl direct
  · have reaches : Ancestor g.directed z y := .tail (.tail (.refl z) reverse) first
    rcases next with edge | pair
    · exact (mag.acyclic _ _ edge reaches).elim
    · exact ((mag.ancestral _ _ pair).2 reaches).elim
  · exact .inr pair

/-- An ordered head of order zero satisfies the first clause of P1.
An unshielded collider with one variable incidence would force either
this incidence or the next center's circle mark to be invariant. -/
theorem head_propagates_from_unshielded_collider (mag : BaseMAG base) {a b c d : V}
    (support : UnshieldedCollider base a b d)
    (ac : a ≠ c) (dc : d ≠ c)
    (circle : CircleAt base b c) (bc : GraphAdj base b c) : InvariantHead base a c := by
  classical
  obtain ⟨intoBfromA, intoBfromD⟩ := unshielded_collider_heads_invariant mag support
  have adjAC := invariant_head_followed_by_circle_shields mag ac intoBfromA circle bc
  have adjDC := invariant_head_followed_by_circle_shields mag dc intoBfromD circle bc
  apply Classical.byContradiction
  intro mayLoseAC
  have existsTail : ∃ candidate, BaseMAG candidate ∧ MarkovEquivalent base candidate ∧ candidate.directed c a := by
    apply Classical.byContradiction
    intro missing
    exact mayLoseAC (fun candidate candidateMAG equal => Classical.byContradiction (fun absent =>
      missing ⟨candidate, candidateMAG, equal, tail_of_absent_head
        (adjacency_symm ((equivalent_same_skeleton mag candidateMAG equal a c).mp adjAC)) absent⟩))
  obtain ⟨witness, exampleMAG, exampleEq, tailA⟩ := existsTail
  apply circle.1
  intro candidate candidateMAG equal
  have inClass := MarkovEquivalent.trans (MarkovEquivalent.symm equal) exampleEq
  have noAD : ¬ GraphAdj candidate a d := fun e => support.2.1
    ((equivalent_same_skeleton mag candidateMAG equal a d).mpr e)
  have noncollider : ¬ (HeadInto candidate a c ∧ HeadInto candidate d c) := by
    intro both
    have witnessed := equivalent_MAG_preserves_unshielded candidateMAG exampleMAG inClass
      (show UnshieldedCollider candidate a c d from ⟨support.1, noAD, both.1, both.2⟩)
    rcases witnessed.2.2.1 with intoC | pairs
    · exact exampleMAG.acyclic c a tailA (.tail (.refl a) intoC)
    · exact (exampleMAG.ancestral a c pairs).2 (.tail (.refl c) tailA)
  have chord := adjacency_symm ((equivalent_same_skeleton mag candidateMAG equal b c).mp bc)
  by_cases first : HeadInto candidate a c
  · have tailD := tail_of_absent_head
      (adjacency_symm ((equivalent_same_skeleton mag candidateMAG equal d c).mp adjDC))
      (fun head => noncollider ⟨first, head⟩)
    exact one_tail_propagates_head candidateMAG tailD (intoBfromD candidate candidateMAG equal) chord
  · have tailA := tail_of_absent_head
      (adjacency_symm ((equivalent_same_skeleton mag candidateMAG equal a c).mp adjAC)) first
    exact one_tail_propagates_head candidateMAG tailA (intoBfromA candidate candidateMAG equal) chord

#print axioms head_propagates_from_unshielded_collider

end CtfLean.P1UnshieldedSupport
