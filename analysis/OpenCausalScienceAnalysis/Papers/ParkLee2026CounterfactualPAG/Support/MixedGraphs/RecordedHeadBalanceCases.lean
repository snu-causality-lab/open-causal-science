import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RecordedCircleCompletion

/-! Local R0–R3 cases of the marked balance proof. A surviving failure
has a strictly earlier center or a strictly later source. -/

namespace CtfLean.RecordedHeadBalanceCases

open BowDownward LatentProjection MSeparation
open LEGMarkSelection LEGMarkEquivalence
open OrientationRuleRun OrientationRuleSaturation SaturatedMarkDiscrimination RecordedCircleCompletion

variable {V : Type} {base : Diagram V} {marks : Marks V}

private theorem swap_adj {g : Diagram V} {x y : V} (edge : GraphAdj g x y) : GraphAdj g y x :=
  edge.elim (fun direct => .inr (.inl direct)) fun r =>
    r.elim Or.inl (fun pair => .inr (.inr (pair.elim Or.inr Or.inl)))

structure HeadBalanceFailure (base : Diagram V) (marks : Marks V) (x y z : V) : Prop where
  distinct : x ≠ z
  incoming : marks.heads x y
  next : GraphAdj base y z
  circle : marks.circleAt z y
  missing : ¬ marks.heads x z

private theorem chord (saturated : Saturated base marks) {x y z : V}
    (failure : HeadBalanceFailure base marks x y z) : GraphAdj base x z :=
  recorded_head_then_circle_shields saturated failure.distinct failure.incoming failure.next failure.circle

private theorem circle_on_chord (saturated : Saturated base marks) {x y z : V}
    (failure : HeadBalanceFailure base marks x y z) : marks.circleAt x z :=
  no_propagated_head_gives_circle saturated failure.incoming failure.circle failure.next failure.missing

/-- The second CP1 clause follows from R2 without knowing the first. -/
theorem recorded_arrow_then_circle_has_no_reverse_head (saturated : Saturated base marks) {x y z : V}
    (first : marks.arrows x y) (second : GraphAdj base y z) (circle : marks.circleAt z y) :
    ¬ marks.heads z x :=
  fun head => saturated _ _ (.r2HeadTail head first (swap_adj second) circle)

theorem no_R0_balance_failure (mag : BaseMAG base) (run : OrientationRun base marks)
    (saturated : Saturated base marks) {x y z w : V} (failure : HeadBalanceFailure base marks x y z)
    (collider : UnshieldedCollider base x y w) : False := by
  have sound := orientation_run_marks_sound mag run
  have headWY : marks.heads w y :=
    sound.2.2 _ _ ⟨x,collider.1.symm,fun adj => collider.2.1 (swap_adj adj),collider.2.2.2,collider.2.2.1⟩
  have wz : w ≠ z := fun eq => failure.circle.1 (eq ▸ headWY)
  have adjacentWZ := recorded_head_then_circle_shields saturated wz headWY failure.next failure.circle
  have noHeadWZ : ¬ marks.heads w z := fun head =>
    saturated _ _ (.r1 head (swap_adj (chord saturated failure)) collider.1.symm
      (fun edge => collider.2.1 (swap_adj edge)) (circle_on_chord saturated failure))
  have noTailZW : ¬ marks.arrows z w := fun arrow =>
    saturated _ _ (.r2TailHead arrow headWY (swap_adj failure.next) failure.circle)
  exact saturated _ _ (.r3 failure.incoming headWY collider.1 collider.2.1
    (chord saturated failure) adjacentWZ (swap_adj failure.next) (circle_on_chord saturated failure)
    ⟨noHeadWZ,noTailZW⟩ failure.circle)

theorem R1_balance_failure_has_earlier_center (run : OrientationRun base marks)
    (saturated : Saturated base marks) {x y z w : V} (failure : HeadBalanceFailure base marks x y z)
    (fromW : marks.heads w x) (parent : marks.arrows x y) (unshielded : ¬ GraphAdj base w y)
    (different : w ≠ y) : HeadBalanceFailure base marks w x z := by
  have wz : w ≠ z := by
    intro eq
    subst w
    exact unshielded (swap_adj failure.next)
  have atX : marks.circleAt z x :=
    ⟨recorded_arrow_then_circle_has_no_reverse_head saturated parent failure.next failure.circle,
      fun arrow => failure.missing (recorded_arrow_has_head run arrow)⟩
  have atZ : marks.circleAt y z :=
    ⟨fun head => saturated _ _ (.r2TailHead parent head (chord saturated failure) (circle_on_chord saturated failure)),
      fun arrow => failure.circle.1 (recorded_arrow_has_head run arrow)⟩
  exact ⟨wz, fromW, chord saturated failure, atX, fun head =>
    saturated _ _ (.r1 head (swap_adj failure.next) different unshielded atZ)⟩

theorem R2_tail_head_balance_failure_has_later_source (saturated : Saturated base marks)
    {x y z w : V} (failure : HeadBalanceFailure base marks x y z)
    (direction : marks.arrows x w) (fromW : marks.heads w y) :
    HeadBalanceFailure base marks w y z :=
  ⟨fun eq => failure.circle.1 (eq ▸ fromW), fromW, failure.next, failure.circle, fun head =>
    saturated _ _ (.r2TailHead direction head (chord saturated failure) (circle_on_chord saturated failure))⟩

theorem R2_head_tail_balance_failure_has_earlier_center (run : OrientationRun base marks)
    (saturated : Saturated base marks) {x y z w : V} (failure : HeadBalanceFailure base marks x y z)
    (first : marks.heads x w) (parent : marks.arrows w y) :
    HeadBalanceFailure base marks x w z := by
  have fromW := recorded_arrow_has_head run parent
  have wz : w ≠ z := fun eq => failure.circle.1 (eq ▸ fromW)
  have adjacent := recorded_head_then_circle_shields saturated wz fromW failure.next failure.circle
  have atW : marks.circleAt z w :=
    ⟨recorded_arrow_then_circle_has_no_reverse_head saturated parent failure.next failure.circle,
      fun tail => saturated _ _ (.r2HeadTail first tail (chord saturated failure) (circle_on_chord saturated failure))⟩
  exact ⟨failure.distinct, first, adjacent, atW, failure.missing⟩

theorem no_R3_balance_failure (mag : BaseMAG base) (run : OrientationRun base marks)
    (saturated : Saturated base marks) {x y z u v : V} (failure : HeadBalanceFailure base marks x y z)
    (headUY : marks.heads u y) (headVY : marks.heads v y) (distinct : u ≠ v) (unshielded : ¬ GraphAdj base u v)
    (adjUX : GraphAdj base u x) (adjVX : GraphAdj base v x)
    (notCollider : ¬ TripleCollider base u x v) : False := by
  have uz : u ≠ z := fun eq => failure.circle.1 (eq ▸ headUY)
  have vz : v ≠ z := fun eq => failure.circle.1 (eq ▸ headVY)
  have adjUZ := recorded_head_then_circle_shields saturated uz headUY failure.next failure.circle
  have adjVZ := recorded_head_then_circle_shields saturated vz headVY failure.next failure.circle
  have notZU : ¬ marks.arrows z u := fun arrow =>
    saturated _ _ (.r2TailHead arrow headUY (swap_adj failure.next) failure.circle)
  have notZV : ¬ marks.arrows z v := fun arrow =>
    saturated _ _ (.r2TailHead arrow headVY (swap_adj failure.next) failure.circle)
  by_cases hu : marks.heads u z
  · have hv : marks.heads v z := by
      apply Classical.byContradiction
      intro absent
      exact saturated _ _ (.r1 hu (swap_adj adjVZ) distinct unshielded ⟨absent,notZV⟩)
    have notXU : ¬ marks.arrows x u := fun arrow =>
      saturated _ _ (.r2TailHead arrow hu (chord saturated failure) (circle_on_chord saturated failure))
    have notXV : ¬ marks.arrows x v := fun arrow =>
      saturated _ _ (.r2TailHead arrow hv (chord saturated failure) (circle_on_chord saturated failure))
    have actual := orientation_run_respects_marks mag run
    have noUX : ¬ marks.heads u x := fun first => by
      by_cases second : marks.heads v x
      · exact notCollider ⟨actual.heads _ _ first, actual.heads _ _ second⟩
      · exact saturated _ _ (.r1 first (swap_adj adjVX) distinct unshielded ⟨second,notXV⟩)
    have noVX : ¬ marks.heads v x := fun second =>
      saturated _ _ (.r1 second (swap_adj adjUX) distinct.symm (fun e => unshielded (swap_adj e))
        ⟨noUX,notXU⟩)
    exact saturated _ _ (.r3 hu hv distinct unshielded adjUX adjVX (chord saturated failure)
      ⟨noUX,notXU⟩ ⟨noVX,notXV⟩ (circle_on_chord saturated failure))
  · have hv : ¬ marks.heads v z := fun head =>
      saturated _ _ (.r1 head (swap_adj adjUZ) distinct.symm (fun e => unshielded (swap_adj e)) ⟨hu,notZU⟩)
    exact saturated _ _ (.r3 headUY headVY distinct unshielded adjUZ adjVZ (swap_adj failure.next)
      ⟨hu,notZU⟩ ⟨hv,notZV⟩ failure.circle)

#print axioms no_R0_balance_failure
#print axioms no_R3_balance_failure

end CtfLean.RecordedHeadBalanceCases
