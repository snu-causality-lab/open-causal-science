import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvariantOrderedColliders

/-! The semantic circle marks and the adjacency part of Zhang's balance
property. The remaining head-propagation implication is stated explicitly. -/

namespace CtfLean.InvariantMarkBalance

open BowDownward LatentProjection MSeparation
open LEGMarkSelection LEGMarkEquivalence LoyalMAGCompletion
open InvariantUnshieldedColliders InvariantOrderedColliders

variable {V : Type} {base oriented : Diagram V}

def InvariantTail (base : Diagram V) (x y : V) : Prop :=
  ∀ candidate, BaseMAG candidate → MarkovEquivalent base candidate → candidate.directed x y

def CircleAt (base : Diagram V) (x y : V) : Prop :=
  ¬ InvariantHead base y x ∧ ¬ InvariantTail base x y

private theorem adjacency_symm {g : Diagram V} {x y : V} (adj : GraphAdj g x y) : GraphAdj g y x := by
  rcases adj with forward | backward | spouses
  · exact .inr (.inl forward)
  · exact .inl backward
  · exact .inr (.inr (spouses.elim Or.inr Or.inl))

private theorem head_adjacency {g : Diagram V} {x y : V} (present : HeadInto g x y) : GraphAdj g x y :=
  present.elim Or.inl (fun e => .inr (.inr e))

private theorem tails_exclude_heads {g : Diagram V} (mag : BaseMAG g) {x y : V}
    (arrow : g.directed x y) (head : HeadInto g y x) : False := by
  rcases head with backward | spouses
  · exact mag.acyclic x y arrow (.tail (.refl y) backward)
  · exact (mag.ancestral y x spouses).2 (.tail (.refl x) arrow)

private theorem self_equivalent (g : Diagram V) : MarkovEquivalent g g :=
  fun _ _ _ _ _ _ => Iff.rfl

private theorem circle_at_pair {x y : V} (circle : CirclePair base x y) : CircleAt base x y :=
  ⟨circle.2, fun allTails => circle.1 (fun candidate mag same => .inl (allTails candidate mag same))⟩

theorem circle_can_be_tail (mag : BaseMAG base) {x y : V} (adj : GraphAdj base x y)
    (circle : CircleAt base x y) :
    ∃ candidate, BaseMAG candidate ∧ MarkovEquivalent base candidate ∧ candidate.directed x y := by
  apply Classical.byContradiction
  intro no
  apply circle.1
  intro candidate candidateMAG equal
  have present := (equivalent_same_skeleton mag candidateMAG equal x y).mp adj
  rcases present with direct | reverse | spouses
  · exact (no ⟨candidate, candidateMAG, equal, direct⟩).elim
  · exact .inl reverse
  · exact .inr (spouses.elim Or.inr Or.inl)

theorem circle_can_be_head (mag : BaseMAG base) {x y : V} (adj : GraphAdj base x y)
    (circle : CircleAt base x y) :
    ∃ candidate, BaseMAG candidate ∧ MarkovEquivalent base candidate ∧ HeadInto candidate y x := by
  apply Classical.byContradiction
  intro no
  apply circle.2
  intro candidate candidateMAG equal
  have present := (equivalent_same_skeleton mag candidateMAG equal x y).mp adj
  rcases present with direct | reverse | spouses
  · exact direct
  · exact (no ⟨candidate, candidateMAG, equal, .inl reverse⟩).elim
  · exact (no ⟨candidate, candidateMAG, equal, .inr (spouses.elim Or.inr Or.inl)⟩).elim

/-- An invariant head followed by a circle mark must be shielded.
Otherwise two members of the class disagree on an unshielded collider. -/
theorem invariant_head_followed_by_circle_shields (mag : BaseMAG base) {x y z : V}
    (distinct : x ≠ z) (head : InvariantHead base x y)
    (circle : CircleAt base y z) (adj : GraphAdj base y z) :
    GraphAdj base x z := by
  apply Classical.byContradiction
  intro unshielded
  obtain ⟨before, headMAG, headEqual, possibleHead⟩ := circle_can_be_head mag adj circle
  obtain ⟨after, tailMAG, tailEqual, possibleTail⟩ := circle_can_be_tail mag adj circle
  have absent : ¬ GraphAdj before x z := fun present =>
    unshielded ((equivalent_same_skeleton mag headMAG headEqual x z).mpr present)
  have collider : UnshieldedCollider before x y z :=
    ⟨distinct, absent, head before headMAG headEqual, possibleHead⟩
  have sameClass := MarkovEquivalent.trans (MarkovEquivalent.symm headEqual) tailEqual
  have colliderAfter := equivalent_MAG_preserves_unshielded headMAG tailMAG sameClass collider
  exact tails_exclude_heads tailMAG possibleTail colliderAfter.2.2.2

/-- The head-propagation clause in the no-selection form of P1.
In the relevant configuration adjacency already follows from
`invariant_head_followed_by_circle_shields`. -/
def InvariantHeadBalance (base : Diagram V) : Prop :=
  ∀ x y z, x ≠ y → y ≠ z → x ≠ z → InvariantHead base x y →
    CircleAt base y z → GraphAdj base y z → InvariantHead base x z

private theorem circle_looks_like_base {x y : V}
    (present : GraphAdj (circleSubdiagram base) x y) : GraphAdj base x y ∧ CirclePair base x y := by
  rcases present with forward | reverse | spouses
  · exact ⟨.inl forward.1, forward.2⟩
  · exact ⟨.inr (.inl reverse.1), ⟨reverse.2.2, reverse.2.1⟩⟩
  · rcases spouses with forward | reverse
    · exact ⟨.inr (.inr (.inl forward.1)), forward.2⟩
    · exact ⟨.inr (.inr (.inr reverse.1)), ⟨reverse.2.2, reverse.2.1⟩⟩

private theorem base_looks_like_circle {x y : V} (present : GraphAdj base x y)
    (circle : CirclePair base x y) : GraphAdj (circleSubdiagram base) x y := by
  rcases present with forward | reverse | spouses
  · exact .inl ⟨forward, circle⟩
  · exact .inr (.inl ⟨reverse, ⟨circle.2, circle.1⟩⟩)
  · rcases spouses with forward | backwards
    · exact .inr (.inr (.inl ⟨forward, circle⟩))
    · exact .inr (.inr (.inr ⟨backwards, ⟨circle.2, circle.1⟩⟩))

private theorem no_self_adjacency (mag : BaseMAG base) (x : V) : ¬ GraphAdj base x x := by
  rintro (dir | reverse | spouses)
  · exact mag.acyclic x x dir (.refl x)
  · exact mag.acyclic x x reverse (.refl x)
  · exact (mag.ancestral x x spouses).1 (.refl x)

theorem circle_chords_retained_of_balance (mag : BaseMAG base) (balance : InvariantHeadBalance base)
    {x y z : V} (left : GraphAdj (circleSubdiagram base) x y)
    (right : GraphAdj (circleSubdiagram base) y z) (chord : GraphAdj base x z) :
    GraphAdj (circleSubdiagram base) x z := by
  classical
  have ⟨leftOld, leftCircle⟩ := circle_looks_like_base left
  have ⟨rightOld, rightCircle⟩ := circle_looks_like_base right
  have xy : x ≠ y := fun same => no_self_adjacency mag x (same.symm ▸ leftOld)
  have yz : y ≠ z := fun same => no_self_adjacency mag y (same.symm ▸ rightOld)
  have xz : x ≠ z := fun same => no_self_adjacency mag x (same.symm ▸ chord)
  apply base_looks_like_circle chord
  constructor
  · intro head
    have circle := circle_at_pair (x := z) (y := y) ⟨rightCircle.2, rightCircle.1⟩
    exact leftCircle.1 (balance x z y xz yz.symm xy head circle (adjacency_symm rightOld))
  · intro head
    exact rightCircle.2 (balance z x y xz.symm xy yz.symm head (circle_at_pair leftCircle) leftOld)

theorem circle_collider_free_of_balance (mag : BaseMAG base) (balance : InvariantHeadBalance base) :
    ∀ x y z, ¬ UnshieldedCollider (circleSubdiagram base) x y z := by
  apply circle_collider_free_of_retained_chords mag
  intro x y z colliders chord
  exact circle_chords_retained_of_balance mag balance (head_adjacency colliders.1)
    (adjacency_symm (head_adjacency colliders.2)) chord

theorem completed_marks_keep_invariant_head (mag : BaseMAG base) {x y : V}
    (fixed : InvariantHead base x y) : HeadInto (completeWith base oriented) x y := by
  classical
  have present := head_adjacency (fixed base mag (self_equivalent base))
  by_cases alsoFixed : InvariantHead base y x
  · exact .inr (.inl ⟨present, fixed, alsoFixed⟩)
  · exact .inl ⟨present, .inl ⟨fixed, alsoFixed⟩⟩

theorem completed_marks_keep_skeleton
    (pure : ∀ x y, ¬ oriented.bidirected x y)
    (circleSkeleton : ∀ x y, GraphAdj (circleSubdiagram base) x y ↔ GraphAdj oriented x y) :
    ∀ x y, GraphAdj base x y ↔ GraphAdj (completeWith base oriented) x y := by
  classical
  intro x y
  constructor
  · intro present
    by_cases head : InvariantHead base x y
    · by_cases reverse : InvariantHead base y x
      · exact .inr (.inr (.inl ⟨present, head, reverse⟩))
      · exact .inl ⟨present, .inl ⟨head, reverse⟩⟩
    · by_cases reverse : InvariantHead base y x
      · exact .inr (.inl ⟨adjacency_symm present, .inl ⟨reverse, head⟩⟩)
      · have presentCircle := (circleSkeleton x y).mp (base_looks_like_circle present ⟨head, reverse⟩)
        rcases presentCircle with fwd | back | twins
        · exact .inl ⟨present, .inr ⟨⟨head, reverse⟩, fwd⟩⟩
        · exact .inr (.inl ⟨adjacency_symm present, .inr ⟨⟨reverse, head⟩, back⟩⟩)
        · exact (twins.elim (pure _ _) (pure _ _)).elim
  · rintro (fwd | reverse | spouse)
    · exact fwd.1
    · exact adjacency_symm reverse.1
    · exact spouse.elim And.left (fun reversed => adjacency_symm reversed.1)

theorem loyal_circle_completion_drops_heads (mag : BaseMAG base)
    (orientationAcyclic : ∀ x y, oriented.directed x y → ¬ Ancestor oriented.directed y x)
    (keepsCircleArrows : Subrel (circleSubdiagram base).directed oriented.directed) {x y : V}
    (head : HeadInto (completeWith base oriented) x y) : HeadInto base x y := by
  rcases head with arrow | spouses
  · rcases arrow.2 with fixed | ⟨circles, direction⟩
    · exact fixed.1 base mag (self_equivalent base)
    · rcases arrow.1 with direct | backward | pair
      · exact .inl direct
      · have opposing := keepsCircleArrows (x := y) (y := x)
          ⟨backward, ⟨circles.2, circles.1⟩⟩
        exact (orientationAcyclic x y direction (.tail (.refl y) opposing)).elim
      · exact .inr pair
  · exact .inr (complete_spouses_are_invariant spouses base mag (self_equivalent base))

theorem loyal_circle_completion_same_unshielded
    (mag : BaseMAG base) (orientationMAG : BaseMAG oriented)
    (pure : ∀ x y, ¬ oriented.bidirected x y)
    (circleSkeleton : ∀ x y, GraphAdj (circleSubdiagram base) x y ↔ GraphAdj oriented x y)
    (keepsCircleArrows : Subrel (circleSubdiagram base).directed oriented.directed) :
    ∀ x y z, UnshieldedCollider base x y z ↔ UnshieldedCollider (completeWith base oriented) x y z := by
  intro x y z
  have skeleton := completed_marks_keep_skeleton pure circleSkeleton x z
  constructor
  · intro collider
    obtain ⟨fixed₁, fixed₂⟩ := unshielded_collider_heads_invariant mag collider
    exact ⟨collider.1, fun e => collider.2.1 (skeleton.mpr e),
      completed_marks_keep_invariant_head mag fixed₁, completed_marks_keep_invariant_head mag fixed₂⟩
  · intro collider
    exact ⟨collider.1, fun e => collider.2.1 (skeleton.mp e),
      loyal_circle_completion_drops_heads mag orientationMAG.acyclic keepsCircleArrows collider.2.2.1,
      loyal_circle_completion_drops_heads mag orientationMAG.acyclic keepsCircleArrows collider.2.2.2⟩

#print axioms invariant_head_followed_by_circle_shields
#print axioms circle_collider_free_of_balance
#print axioms loyal_circle_completion_same_unshielded

end CtfLean.InvariantMarkBalance
