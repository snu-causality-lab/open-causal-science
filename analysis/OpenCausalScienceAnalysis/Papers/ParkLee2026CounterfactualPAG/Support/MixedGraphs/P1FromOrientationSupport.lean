import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.P1DiscriminatingAdjacency
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LoyalCompletionWithBalance

/-! The minimum-counterexample argument for P1. The remaining premise
is that each semantic invariant arrowhead has an orientation-rule support. -/

namespace CtfLean.P1FromOrientationSupport

open BowDownward LatentProjection MSeparation MaximalProjectionCompletion FiniteExogenous
open LEGMarkSelection LEGMarkEquivalence LEGRanking LoyalMAGCompletion InvariantMarkBalance
open InvariantUnshieldedColliders P1UnshieldedSupport P1OrientationSupport
open InvariantDiscriminatingPrefix HeadSaturatedSpouseScan P1DiscriminatingAdjacency
open ShortestDirectedRoutes

variable {V : Type} {base : Diagram V}

def ReversedDiscriminatingSupport (base : Diagram V) (target center : V) : Prop :=
  ∃ source first after beforeCenter,
    InvariantHead base source first ∧ InvariantSpouseRoute base first after center ∧
    (source :: first :: (after ++ [target])).Nodup ∧
    InvariantParentColliderPrefix base target source beforeCenter center ∧
    (∀ q ∈ first :: after, q ≠ center →
      ∃ before, InvariantParentColliderPrefix base target source before q ∧ InvariantTail base q target ∧
        (source :: (before ++ [q, target])).Nodup ∧ before ⊆ first :: after) ∧
    (¬ GraphAdj base source target) ∧ InvariantHead base center target

inductive OrientationSupport (base : Diagram V) : V → V → Prop
  | collider : UnshieldedCollider base x y w → OrientationSupport base x y
  | parent : InvariantHead base w x → InvariantTail base x y →
      (¬ GraphAdj base w y) → OrientationSupport base x y
  | tailHead : InvariantTail base x w → InvariantHead base w y →
      GraphAdj base x y → OrientationSupport base x y
  | headTail : InvariantHead base x w → InvariantTail base w y →
      GraphAdj base x y → OrientationSupport base x y
  | fork : UnshieldedCollider base u y v → GraphAdj base u x → GraphAdj base v x → GraphAdj base x y →
      (∀ candidate, BaseMAG candidate → MarkovEquivalent base candidate →
        ¬ (HeadInto candidate u x ∧ HeadInto candidate v x)) → OrientationSupport base x y
  | reversedDiscrimination : ReversedDiscriminatingSupport base x y → OrientationSupport base x y

def OrientationRulesSupportAllInvariantHeads (base : Diagram V) : Prop :=
  ∀ x y, InvariantHead base x y → OrientationSupport base x y

private theorem flipped_adj {g : Diagram V} {x y : V} (adj : GraphAdj g x y) : GraphAdj g y x := by
  rcases adj with direct | reverse | pair
  · exact .inr (.inl direct)
  · exact .inl reverse
  · exact .inr (.inr (pair.elim Or.inr Or.inl))

private theorem tail_head {x y : V} (direct : InvariantTail base x y) : InvariantHead base x y :=
  fun candidate mag equal => .inl (direct candidate mag equal)

private theorem list_has_maximum (rank : V → Nat) (has : V → Prop) (xs : List V)
    (someCandidate : ∃ x, x ∈ xs ∧ has x) :
    ∃ best, best ∈ xs ∧ has best ∧ ∀ x, x ∈ xs → has x → rank x ≤ rank best := by
  classical
  induction xs with
  | nil =>
    obtain ⟨x, h, _⟩ := someCandidate
    exact (List.not_mem_nil h).elim
  | cons x xs ih =>
    by_cases still : ∃ y, y ∈ xs ∧ has y
    · obtain ⟨y, inTail, accepted, maxTail⟩ := ih still
      by_cases chooseHead : has x ∧ rank y < rank x
      · refine ⟨x, List.mem_cons_self, chooseHead.1, ?_⟩
        intro z present chosen
        rcases List.mem_cons.mp present with rfl | late
        · exact Nat.le_refl _
        · exact Nat.le_trans (maxTail z late chosen) (Nat.le_of_lt chooseHead.2)
      · refine ⟨y, List.mem_cons_of_mem _ inTail, accepted, ?_⟩
        intro z present chosen
        rcases List.mem_cons.mp present with rfl | late
        · exact Nat.le_of_not_gt (fun higher => chooseHead ⟨chosen, higher⟩)
        · exact maxTail z late chosen
    · have chosen : has x := by
        obtain ⟨y, appears, good⟩ := someCandidate
        rcases List.mem_cons.mp appears with rfl | tail
        · exact good
        · exact (still ⟨y, tail, good⟩).elim
      refine ⟨x, List.mem_cons_self, chosen, ?_⟩
      intro y member accepts
      rcases List.mem_cons.mp member with rfl | later
      · exact Nat.le_refl _
      · exact (still ⟨y, later, accepts⟩).elim

private theorem nodup_append_fresh {nodes : List V} {z : V}
    (simple : nodes.Nodup) (fresh : z ∉ nodes) : (nodes ++ [z]).Nodup := by
  refine List.nodup_append.mpr ⟨simple, by simp, ?_⟩
  intro a occurs b onEnd
  cases List.mem_singleton.mp onEnd
  intro eq
  subst a
  exact fresh occurs

private theorem adjacency_excludes_loop (mag : BaseMAG base) {x y : V} (adj : GraphAdj base x y) : x ≠ y := by
  intro eq
  subst y
  rcases adj with forward | reverse | pair
  · exact mag.acyclic _ _ forward (.refl _)
  · exact mag.acyclic _ _ reverse (.refl _)
  · exact (mag.ancestral _ _ pair).1 (.refl _)

private theorem reversed_support_apply (mag : BaseMAG base) {x y z : V}
    (support : ReversedDiscriminatingSupport base x y)
    (xz : x ≠ z) (fromX : InvariantHead base x y)
    (intoCircle : GraphAdj base y z) (circle : CircleAt base y z)
    (ancestorP1 : ∀ r q, r ≠ z → InvariantTail base q y →
      InvariantHead base r q → CircleAt base q z → GraphAdj base q z → InvariantHead base r z) :
    InvariantHead base x z := by
  obtain ⟨s, first, after, before, intoFirst, spouses, simple, full, parents, nonadjacent, back⟩ := support
  have circleAdjacent := invariant_head_followed_by_circle_shields mag xz fromX circle intoCircle
  have sourceDistinct : s ≠ x := fun eq => (List.nodup_cons.mp simple).1
    (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.mpr eq)))
  have sourceNotCircle : s ≠ z := by
    intro eq
    subst s
    exact nonadjacent (flipped_adj circleAdjacent)
  have circleOutside : z ∉ first :: after := by
    intro occurs
    obtain ⟨_, _, invParent, _, _⟩ := parents z occurs (adjacency_excludes_loop mag intoCircle).symm
    exact circle.1 (invariant_tail_then_head mag invParent fromX (flipped_adj intoCircle))
  have simpleNoTarget : (s :: first :: after).Nodup := by
    have truncated := (List.sublist_append_left after [x]).cons_cons first |>.cons_cons s
    exact truncated.nodup simple
  have revised : (s :: first :: (after ++ [z])).Nodup := by
    exact nodup_append_fresh simpleNoTarget (fun occurs =>
      (List.mem_cons.mp occurs).elim (fun eq => sourceNotCircle eq.symm) circleOutside)
  have all (q : V) (included : q ∈ first :: after) (notCenter : q ≠ y) :
      ∃ before, InvariantParentColliderPrefix base x s before q ∧ InvariantTail base q x ∧
        (s :: (before ++ [q, z, x])).Nodup := by
    obtain ⟨before, prefixPath, isParent, nodup, contained⟩ := parents q included notCenter
    have fresh : z ∉ s :: (before ++ [q, x]) := by
      intro occurs
      rcases List.mem_cons.mp occurs with atSource | later
      · exact sourceNotCircle atSource.symm
      · rcases List.mem_append.mp later with inner | last
        · exact circleOutside (contained inner)
        · rcases List.mem_cons.mp last with atParent | atTarget
          · exact circleOutside (atParent.symm ▸ included)
          · exact xz (List.mem_singleton.mp atTarget).symm
    have extended := nodup_append_fresh nodup fresh
    have swap : ((s :: (before ++ [q, x])) ++ [z]).Perm (s :: (before ++ [q, z, x])) := by
      simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using
        ((List.Perm.swap z x []).cons q |>.append_left before |>.cons s)
    exact ⟨before, prefixPath, isParent, swap.nodup_iff.mp extended⟩
  exact head_propagates_from_reversed_discrimination mag intoFirst spouses revised full all
    sourceDistinct xz nonadjacent fromX back intoCircle circle ancestorP1

private def Failure (base : Diagram V) (x y z : V) : Prop :=
  x ≠ z ∧ InvariantHead base x y ∧ CircleAt base y z ∧ GraphAdj base y z ∧ ¬ InvariantHead base x z

/-- Zhang's minimum-counterexample proof, given support for each
semantic invariant head. The smaller center and the larger source
are measured in any topological order of the original MAG. -/
theorem invariant_head_balance_of_orientation_support (mag : BaseMAG base) (finite : Enumerated V)
    (supports : OrientationRulesSupportAllInvariantHeads base) : InvariantHeadBalance base := by
  classical
  intro a b c _ _ ac fixed circle edge
  apply Classical.byContradiction
  intro missing
  obtain ⟨rank, ranked⟩ := finite_acyclic_has_ranking finite base (fun _ _ arrow => mag.acyclic _ _ arrow)
  let centerAt (n : Nat) := ∃ x y z, rank y = n ∧ Failure base x y z
  obtain ⟨_, ⟨start, y, value, rankY, startFailure⟩, minCenter⟩ :=
    nat_minimum (show ∃ n, centerAt n from ⟨rank b, a, b, c, rfl, ac, fixed, circle, edge, missing⟩)
  obtain ⟨vertices, includes⟩ := finite
  obtain ⟨x, _, ⟨z, xz, intoY, atY, leg, noXZ⟩, maxSource⟩ :=
    list_has_maximum rank (fun x => ∃ z, Failure base x y z) vertices
      ⟨start, includes start, value, startFailure⟩
  have beforeCenter (r q : V) (ne : r ≠ z) (parent : InvariantTail base q y)
      (intoQ : InvariantHead base r q) (atQ : CircleAt base q z) (legQ : GraphAdj base q z) :
      InvariantHead base r z := by
    apply Classical.byContradiction
    intro absent
    have le := minCenter (rank q) (show centerAt (rank q) from ⟨r, q, z, rfl, ne, intoQ, atQ, legQ, absent⟩)
    rw [← rankY] at le
    exact Nat.not_le_of_gt (ranked (parent base mag (fun _ _ _ _ _ _ => Iff.rfl))) le
  have afterSource (w : V) (wz : w ≠ z) (child : InvariantTail base x w)
      (intoFromW : InvariantHead base w y) : InvariantHead base w z := by
    apply Classical.byContradiction
    intro absent
    have le := maxSource w (includes w) ⟨z, wz, intoFromW, atY, leg, absent⟩
    exact Nat.not_le_of_gt (ranked (child base mag (fun _ _ _ _ _ _ => Iff.rfl))) le
  apply noXZ
  cases supports x y intoY with
  | collider coll =>
    have wz : _ ≠ z := fun equal => atY.1 (equal ▸ (unshielded_collider_heads_invariant mag coll).2)
    exact head_propagates_from_unshielded_collider mag coll xz wz atY leg
  | @parent w _ _ fromW direction uncovered =>
    have wz : w ≠ z := by
      intro eq
      subst w
      exact uncovered (flipped_adj leg)
    exact head_propagates_from_unshielded_parent mag xz fromW direction uncovered leg atY
      (fun variableAtX adjXZ => beforeCenter _ _ wz direction fromW variableAtX adjXZ)
  | tailHead direction fromW chord =>
    have wz : _ ≠ z := fun eq => atY.1 (eq ▸ fromW)
    exact head_propagates_after_tail_then_head mag xz direction intoY leg atY (afterSource _ wz direction fromW)
  | headTail fromX direction chord =>
    have wz : _ ≠ z := fun eq => atY.1 (eq ▸ tail_head direction)
    exact head_propagates_after_head_then_tail mag xz wz fromX direction chord leg atY
      (fun atW adjacent => beforeCenter _ _ xz direction fromX atW adjacent)
  | fork coll left right chord noncollider =>
    exact head_propagates_from_noncollider_fork mag xz coll left right chord noncollider leg atY
  | reversedDiscrimination support =>
    exact reversed_support_apply mag support xz intoY leg atY beforeCenter

theorem loyal_MAG_exists_of_orientation_support (mag : BaseMAG base) (finite : Enumerated V)
    (supports : OrientationRulesSupportAllInvariantHeads base) :
    ∃ leg, LEGMarkSchedule.LoyalEquivalent base leg :=
  LoyalCompletionWithBalance.loyal_MAG_exists mag finite
    (invariant_head_balance_of_orientation_support mag finite supports)

#print axioms invariant_head_balance_of_orientation_support
#print axioms loyal_MAG_exists_of_orientation_support

end CtfLean.P1FromOrientationSupport
