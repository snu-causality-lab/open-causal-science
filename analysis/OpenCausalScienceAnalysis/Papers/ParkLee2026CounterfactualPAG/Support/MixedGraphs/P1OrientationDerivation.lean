import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.P1OrientationSupport

/-! Invariant marks derived without discrimination satisfy head
propagation by induction on their orientation. -/

namespace CtfLean.P1OrientationDerivation

open BowDownward LatentProjection MSeparation LEGMarkSelection LEGMarkEquivalence
open LoyalMAGCompletion InvariantMarkBalance InvariantUnshieldedColliders
open P1UnshieldedSupport P1OrientationSupport

variable {V : Type} {base : Diagram V}

/-- Derivations using the unshielded-collider, unshielded-parent,
triangle and noncollider-fork rules. -/
inductive HeadDerivedFromLocalRules (base : Diagram V) : V → V → Prop
  | collider : UnshieldedCollider base x y w → HeadDerivedFromLocalRules base x y
  | parent : HeadDerivedFromLocalRules base w x → InvariantTail base x y →
      (¬ GraphAdj base w y) → HeadDerivedFromLocalRules base x y
  | tailHead : InvariantTail base x w → HeadDerivedFromLocalRules base w y →
      GraphAdj base x y → HeadDerivedFromLocalRules base x y
  | headTail : HeadDerivedFromLocalRules base x w → InvariantTail base w y →
      GraphAdj base x y → HeadDerivedFromLocalRules base x y
  | fork : UnshieldedCollider base u y v → GraphAdj base u x → GraphAdj base v x → GraphAdj base x y →
      (∀ candidate, BaseMAG candidate → MarkovEquivalent base candidate →
        ¬ (HeadInto candidate u x ∧ HeadInto candidate v x)) → HeadDerivedFromLocalRules base x y

private theorem fork_head (mag : BaseMAG base) {u v x y : V}
    (first : InvariantHead base u y) (second : InvariantHead base v y)
    (left : GraphAdj base u x) (right : GraphAdj base v x) (final : GraphAdj base x y)
    (noncollider : ∀ candidate, BaseMAG candidate → MarkovEquivalent base candidate →
      ¬ (HeadInto candidate u x ∧ HeadInto candidate v x)) : InvariantHead base x y := by
  intro candidate candMAG equal
  have sameGraph := equivalent_same_skeleton mag candMAG equal
  have choose {a : V} (adjacent : GraphAdj candidate a x) (noHead : ¬ HeadInto candidate a x) :
      candidate.directed x a := by
    rcases adjacent with direct | reverse | pair
    · exact (noHead (.inl direct)).elim
    · exact reverse
    · exact (noHead (.inr pair)).elim
  have lift {a : V} (directed : candidate.directed x a) (head : HeadInto candidate a y) : HeadInto candidate x y := by
    rcases (sameGraph x y).mp final with edge | reverse | pair
    · exact .inl edge
    · have down : Ancestor candidate.directed y a := .tail (.tail (.refl y) reverse) directed
      rcases head with outgoing | paired
      · exact (candMAG.acyclic _ _ outgoing down).elim
      · exact ((candMAG.ancestral _ _ paired).2 down).elim
    · exact .inr pair
  classical
  by_cases leftHead : HeadInto candidate u x
  · exact lift (choose ((sameGraph v x).mp right) (fun e => noncollider candidate candMAG equal ⟨leftHead, e⟩))
      (second candidate candMAG equal)
  · exact lift (choose ((sameGraph u x).mp left) leftHead) (first candidate candMAG equal)

theorem local_rule_derivation_is_sound (mag : BaseMAG base) {x y : V}
    (derivation : HeadDerivedFromLocalRules base x y) : InvariantHead base x y := by
  induction derivation with
  | collider coll => exact (unshielded_collider_heads_invariant mag coll).1
  | parent _ tail _ _ => exact fun candidate candMAG equal => .inl (tail candidate candMAG equal)
  | tailHead tail _ adj ih => exact invariant_tail_then_head mag tail ih adj
  | headTail _ tail adj ih => exact invariant_head_then_tail mag ih tail adj
  | fork coll left right final noncollider =>
    obtain ⟨first, second⟩ := unshielded_collider_heads_invariant mag coll
    exact fork_head mag first second left right final noncollider

private theorem flipped_adj {g : Diagram V} {x y : V} (adj : GraphAdj g x y) : GraphAdj g y x := by
  rcases adj with forward | reverse | pair
  · exact .inr (.inl forward)
  · exact .inl reverse
  · exact .inr (.inr (pair.elim Or.inr Or.inl))

theorem local_rule_derivation_satisfies_P1 (mag : BaseMAG base) {x y : V}
    (derivation : HeadDerivedFromLocalRules base x y) :
    ∀ z, x ≠ z → CircleAt base y z → GraphAdj base y z → InvariantHead base x z := by
  induction derivation with
  | @collider x y w coll =>
    intro z xz circle leg
    have wz : w ≠ z := fun same => circle.1 (same ▸ (unshielded_collider_heads_invariant mag coll).2)
    exact head_propagates_from_unshielded_collider mag coll xz wz circle leg
  | @parent w x y derivation direction uncovered ih =>
    intro z xz circle leg
    have wz : w ≠ z := fun equal => uncovered (equal.symm ▸ flipped_adj leg)
    exact head_propagates_from_unshielded_parent mag xz (local_rule_derivation_is_sound mag derivation)
      direction uncovered leg circle (fun active adj => ih z wz active adj)
  | @tailHead x w y direction derivation chord ih =>
    intro z xz circle leg
    have fromW := local_rule_derivation_is_sound mag derivation
    have wz : w ≠ z := fun equal => circle.1 (equal ▸ fromW)
    exact head_propagates_after_tail_then_head mag xz direction
      (invariant_tail_then_head mag direction fromW chord) leg circle (ih z wz circle leg)
  | @headTail x w y derivation direction chord ih =>
    intro z xz circle leg
    have intoY : InvariantHead base w y := fun candidate candMAG equivalent => .inl (direction candidate candMAG equivalent)
    have wz : w ≠ z := fun equal => circle.1 (equal ▸ intoY)
    exact head_propagates_after_head_then_tail mag xz wz (local_rule_derivation_is_sound mag derivation) direction
      chord leg circle (fun checked adj => ih z xz checked adj)
  | fork coll left right chord noncollider =>
    intro z xz circle leg
    exact head_propagates_from_noncollider_fork mag xz coll left right chord noncollider leg circle

#print axioms local_rule_derivation_satisfies_P1

end CtfLean.P1OrientationDerivation
