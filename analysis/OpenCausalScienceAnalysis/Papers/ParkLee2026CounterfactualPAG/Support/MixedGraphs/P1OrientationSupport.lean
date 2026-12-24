import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.P1UnshieldedSupport

/-! Supporting cases of invariant-head propagation from the ancestral
orientation rules R1–R3. -/

namespace CtfLean.P1OrientationSupport

open BowDownward LatentProjection MSeparation LEGMarkSelection LEGMarkEquivalence
open LoyalMAGCompletion InvariantMarkBalance InvariantUnshieldedColliders P1UnshieldedSupport

variable {V : Type} {base : Diagram V}

private theorem flipped_adj {g : Diagram V} {x y : V} (adj : GraphAdj g x y) : GraphAdj g y x := by
  rcases adj with direct | reverse | pair
  · exact .inr (.inl direct)
  · exact .inl reverse
  · exact .inr (.inr (pair.elim Or.inr Or.inl))

private theorem missing_head_is_tail {g : Diagram V} {x y : V}
    (adj : GraphAdj g x y) (absent : ¬ HeadInto g y x) : g.directed x y := by
  rcases adj with direct | reverse | pair
  · exact direct
  · exact (absent (.inl reverse)).elim
  · exact (absent (.inr (pair.elim Or.inr Or.inl))).elim

private theorem tail_then_head {g : Diagram V} (mag : BaseMAG g) {x y z : V}
    (first : g.directed x y) (second : HeadInto g y z) (chord : GraphAdj g x z) :
    HeadInto g x z := by
  rcases chord with direct | reverse | pair
  · exact .inl direct
  · have reaches : Ancestor g.directed z y := .tail (.tail (.refl z) reverse) first
    rcases second with edge | spouse
    · exact (mag.acyclic _ _ edge reaches).elim
    · exact ((mag.ancestral _ _ spouse).2 reaches).elim
  · exact .inr pair

private theorem head_then_tail {g : Diagram V} (mag : BaseMAG g) {x y z : V}
    (first : HeadInto g x y) (second : g.directed y z) (chord : GraphAdj g x z) :
    HeadInto g x z := by
  rcases chord with direct | reverse | pair
  · exact .inl direct
  · have reaches : Ancestor g.directed y x := .tail (.tail (.refl y) second) reverse
    rcases first with edge | spouse
    · exact (mag.acyclic _ _ edge reaches).elim
    · exact ((mag.ancestral _ _ spouse).2 reaches).elim
  · exact .inr pair

theorem invariant_tail_then_head (mag : BaseMAG base) {x y z : V}
    (first : InvariantTail base x y) (second : InvariantHead base y z) (chord : GraphAdj base x z) :
    InvariantHead base x z := by
  intro candidate candidateMAG equal
  exact tail_then_head candidateMAG (first candidate candidateMAG equal)
    (second candidate candidateMAG equal) ((equivalent_same_skeleton mag candidateMAG equal x z).mp chord)

theorem invariant_head_then_tail (mag : BaseMAG base) {x y z : V}
    (first : InvariantHead base x y) (second : InvariantTail base y z) (chord : GraphAdj base x z) :
    InvariantHead base x z := by
  intro candidate candidateMAG equal
  exact head_then_tail candidateMAG (first candidate candidateMAG equal)
    (second candidate candidateMAG equal) ((equivalent_same_skeleton mag candidateMAG equal x z).mp chord)

private theorem invariant_tail_as_head {x y : V} (tail : InvariantTail base x y) : InvariantHead base x y :=
  fun candidate mag equal => .inl (tail candidate mag equal)

private theorem variable_or_fixed_terminal_mark (mag : BaseMAG base) {x y z : V}
    (xz : x ≠ z) (outer : ¬ GraphAdj base x z) (first : InvariantHead base x y)
    (last : GraphAdj base y z) : InvariantHead base z y ∨ InvariantTail base y z := by
  classical
  by_cases baseHead : HeadInto base z y
  · apply Or.inl
    intro candidate candidateMAG equal
    have original : UnshieldedCollider base x y z :=
      ⟨xz, outer, first base mag (fun _ _ _ _ _ _ => Iff.rfl), baseHead⟩
    exact (equivalent_MAG_preserves_unshielded mag candidateMAG equal original).2.2.2
  · apply Or.inr
    intro candidate candidateMAG equal
    have sameSkeleton := equivalent_same_skeleton mag candidateMAG equal
    apply missing_head_is_tail ((sameSkeleton y z).mp last)
    intro head
    have localCollider : UnshieldedCollider candidate x y z :=
      ⟨xz, fun adjacent => outer ((sameSkeleton x z).mpr adjacent), first candidate candidateMAG equal, head⟩
    exact baseHead (equivalent_MAG_preserves_unshielded candidateMAG mag (MarkovEquivalent.symm equal)
      localCollider).2.2.2

/-- Tail–head generation of the incoming mark (R2). The needed earlier
instance of P1 is the nearer invariant head into the same vertex. -/
theorem head_propagates_after_tail_then_head (mag : BaseMAG base)
    {x w y z : V} (xz : x ≠ z) (first : InvariantTail base x w)
    (incoming : InvariantHead base x y) (leg : GraphAdj base y z) (circle : CircleAt base y z)
    (earlierInstance : InvariantHead base w z) : InvariantHead base x z :=
  invariant_tail_then_head mag first earlierInstance
    (invariant_head_followed_by_circle_shields mag xz incoming circle leg)

/-- Head–tail generation of the incoming mark (R2). A failing instance
would move to the earlier center w on the invariant directed edge w→y. -/
theorem head_propagates_after_head_then_tail (mag : BaseMAG base)
    {x w y z : V} (xz : x ≠ z) (wz : w ≠ z)
    (first : InvariantHead base x w) (second : InvariantTail base w y)
    (adjXY : GraphAdj base x y) (leg : GraphAdj base y z) (circle : CircleAt base y z)
    (earlier : CircleAt base w z → GraphAdj base w z → InvariantHead base x z) :
    InvariantHead base x z := by
  have inY := invariant_head_then_tail mag first second adjXY
  have wzAdj := invariant_head_followed_by_circle_shields mag wz (invariant_tail_as_head second) circle leg
  have noHead : ¬ InvariantHead base z w :=
    fun head => circle.1 (invariant_head_then_tail mag head second (flipped_adj leg))
  classical
  by_cases wzTail : InvariantTail base w z
  · exact invariant_head_then_tail mag first wzTail
      (invariant_head_followed_by_circle_shields mag xz inY circle leg)
  · exact earlier ⟨noHead, wzTail⟩ wzAdj

/-- The incoming directed mark produced by R1 inherits P1 from the
earlier unshielded incoming head. -/
theorem head_propagates_from_unshielded_parent (mag : BaseMAG base)
    {w x y z : V} (xz : x ≠ z) (incoming : InvariantHead base w x)
    (direct : InvariantTail base x y) (unshielded : ¬ GraphAdj base w y)
    (leg : GraphAdj base y z) (circle : CircleAt base y z)
    (earlier : CircleAt base x z → GraphAdj base x z → InvariantHead base w z) :
    InvariantHead base x z := by
  apply Classical.byContradiction
  intro noHeadAtZ
  have adjXZ := invariant_head_followed_by_circle_shields mag xz (invariant_tail_as_head direct) circle leg
  have noHeadAtX : ¬ InvariantHead base z x :=
    fun e => circle.1 (invariant_head_then_tail mag e direct (flipped_adj leg))
  have variableAtX : CircleAt base x z :=
    ⟨noHeadAtX, fun e => noHeadAtZ (invariant_tail_as_head e)⟩
  have earlierHead := earlier variableAtX adjXZ
  have wy : w ≠ y := by
    intro equal
    subst w
    have e := direct base mag (fun _ _ _ _ _ _ => Iff.rfl)
    rcases incoming base mag (fun _ _ _ _ _ _ => Iff.rfl) with reverse | mates
    · exact mag.acyclic _ _ e (.tail (.refl y) reverse)
    · exact (mag.ancestral _ _ mates).2 (.tail (.refl x) e)
  rcases variable_or_fixed_terminal_mark mag wy unshielded earlierHead (flipped_adj leg) with fixed | tail
  · exact noHeadAtZ (invariant_tail_then_head mag direct fixed adjXZ)
  · exact circle.1 (invariant_tail_as_head tail)

private theorem fork_implies_invariant_head (mag : BaseMAG base) {u v x y : V}
    (left : GraphAdj base u x) (right : GraphAdj base v x) (chord : GraphAdj base x y)
    (uHead : InvariantHead base u y) (vHead : InvariantHead base v y)
    (noncollider : ∀ candidate, BaseMAG candidate → MarkovEquivalent base candidate →
      ¬ (HeadInto candidate u x ∧ HeadInto candidate v x)) : InvariantHead base x y := by
  classical
  intro candidate candidateMAG equal
  have sameSkeleton := equivalent_same_skeleton mag candidateMAG equal
  by_cases intoX : HeadInto candidate u x
  · have fromX := missing_head_is_tail (flipped_adj ((sameSkeleton v x).mp right))
      (fun last => noncollider candidate candidateMAG equal ⟨intoX, last⟩)
    exact tail_then_head candidateMAG fromX (vHead candidate candidateMAG equal) ((sameSkeleton x y).mp chord)
  · have fromX := missing_head_is_tail (flipped_adj ((sameSkeleton u x).mp left)) intoX
    exact tail_then_head candidateMAG fromX (uHead candidate candidateMAG equal) ((sameSkeleton x y).mp chord)

/-- The mark obtained by R3 propagates via its two unshielded
collider arms, each of which already satisfies P1. -/
theorem head_propagates_from_noncollider_fork (mag : BaseMAG base)
    {u v x y z : V} (xz : x ≠ z) (collider : UnshieldedCollider base u y v)
    (left : GraphAdj base u x) (right : GraphAdj base v x) (chord : GraphAdj base x y)
    (noncollider : ∀ candidate, BaseMAG candidate → MarkovEquivalent base candidate →
      ¬ (HeadInto candidate u x ∧ HeadInto candidate v x))
    (leg : GraphAdj base y z) (circle : CircleAt base y z) : InvariantHead base x z := by
  obtain ⟨leftHead, rightHead⟩ := unshielded_collider_heads_invariant mag collider
  have uz : u ≠ z := fun equal => circle.1 (equal ▸ leftHead)
  have vz : v ≠ z := fun equal => circle.1 (equal ▸ rightHead)
  have leftZ := head_propagates_from_unshielded_collider mag collider uz vz circle leg
  have rightZ := head_propagates_from_unshielded_collider mag
    (show UnshieldedCollider base v y u from
      ⟨collider.1.symm, fun e => collider.2.1 (flipped_adj e), collider.2.2.2, collider.2.2.1⟩)
    vz uz circle leg
  have start := fork_implies_invariant_head mag left right chord leftHead rightHead noncollider
  have endChord := invariant_head_followed_by_circle_shields mag xz start circle leg
  exact fork_implies_invariant_head mag left right endChord leftZ rightZ noncollider

#print axioms invariant_tail_then_head
#print axioms invariant_head_then_tail
#print axioms head_propagates_after_tail_then_head
#print axioms head_propagates_after_head_then_tail
#print axioms head_propagates_from_unshielded_parent
#print axioms head_propagates_from_noncollider_fork

end CtfLean.P1OrientationSupport
