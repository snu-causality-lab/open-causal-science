import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.HeadSaturatedSpouseScan

/-! Replacing the center of an inducing spouse path along the first
variable-tail arrow of a shortest directed route. -/

namespace CtfLean.HeadSaturatedSpouseReplacement

open BowDownward LatentProjection MaximalProjectionCompletion
open LEGMarkSelection LEGMarkEquivalence LoyalMAGCompletion InvariantMarkBalance
open LoyalHeadSaturatedPaths HeadSaturatedSpouseScan

variable {V : Type} {base : Diagram V}

theorem InvariantSpouseRoute.split_at_member {s t z : V} {after : List V}
    (route : InvariantSpouseRoute base s after t) (member : z ∈ after) :
    ∃ early late, after = early ++ z :: late ∧
      InvariantSpouseRoute base s (early ++ [z]) z ∧ InvariantSpouseRoute base z late t := by
  induction route with
  | here => exact (List.not_mem_nil member).elim
  | @step x y rest t first extra ih =>
    rcases List.mem_cons.mp member with eq | remains
    · subst y
      exact ⟨[], rest, rfl, .step first (.here z), extra⟩
    · obtain ⟨early, late, form, firstPart, lastPart⟩ := ih remains
      exact ⟨y :: early, late, congrArg (List.cons y) form, .step first firstPart, lastPart⟩

private theorem flipped_spouses {g : Diagram V} {x y : V} (pair : Spouses g x y) : Spouses g y x :=
  pair.elim Or.inr Or.inl

/-- A side of the spouse path can be attached to the first variable
child and retains a suffix of the original vertices. -/
theorem variable_tail_shortens_spouse_side (mag : BaseMAG base)
    (balance : InvariantHeadBalance base) (acyclic : Acyclic (headSaturated base))
    (ancestral : ∀ x y, Spouses (headSaturated base) x y →
      ¬ Ancestor (headSaturated base).directed x y ∧ ¬ Ancestor (headSaturated base).directed y x)
    {x z terminal : V} {side : List V} (path : InvariantSpouseRoute base x side terminal)
    (simple : (x :: side).Nodup) (arrow : (headSaturated base).directed x z)
    (variableTail : ¬ InvariantTail base x z)
    (noEndpointArrow : ¬ (headSaturated base).directed terminal z) :
    ∃ dropped kept, side = dropped ++ kept ∧
      InvariantSpouseRoute base z kept terminal ∧ (z :: kept).Nodup := by
  classical
  by_cases included : z ∈ side
  · obtain ⟨before, after, shape, _, retained⟩ := InvariantSpouseRoute.split_at_member path included
    refine ⟨before ++ [z], after, ?_, retained, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using shape
    · have sideSimple := (List.nodup_cons.mp simple).2
      rw [shape] at sideSimple
      exact (List.nodup_append.mp sideSimple).2.1
  · have different : x ≠ z := fun equal => acyclic arrow (equal ▸ .refl x)
    have includingZ : (x :: (side ++ [z])).Nodup := by
      rw [← List.cons_append, List.nodup_append]
      refine ⟨simple, by simp, ?_⟩
      intro first present last atZ
      have lastIs : last = z := List.mem_singleton.mp atZ
      subst last
      intro firstIs
      subst first
      exact (List.mem_cons.mp present).elim (fun eq => different eq.symm) included
    have meets := (variable_tail_spouse_route_scan mag balance acyclic ancestral path arrow variableTail
      includingZ).resolve_right noEndpointArrow
    obtain ⟨meeting, member, spouses⟩ := meets
    obtain ⟨before, after, shape, _, retained⟩ := InvariantSpouseRoute.split_at_member path member
    refine ⟨before, meeting :: after, shape, .step (flipped_spouses spouses) retained, ?_⟩
    have sideSimple := (List.nodup_cons.mp simple).2
    rw [shape] at sideSimple
    refine List.nodup_cons.mpr ⟨fun mem => included (shape.symm ▸ List.mem_append_right _ mem), ?_⟩
    exact (List.nodup_append.mp sideSimple).2.1

/-- The two sides can be shortened simultaneously around the first
variable child of a collider. The same child occurs on both sides. -/
theorem variable_tail_replaces_spouse_center (mag : BaseMAG base)
    (balance : InvariantHeadBalance base) (acyclic : Acyclic (headSaturated base))
    (ancestral : ∀ x y, Spouses (headSaturated base) x y →
      ¬ Ancestor (headSaturated base).directed x y ∧ ¬ Ancestor (headSaturated base).directed y x)
    {x z left right : V} {towardLeft towardRight : List V}
    (leftPath : InvariantSpouseRoute base x towardLeft left)
    (rightPath : InvariantSpouseRoute base x towardRight right)
    (simpleLeft : (x :: towardLeft).Nodup) (simpleRight : (x :: towardRight).Nodup)
    (arrow : (headSaturated base).directed x z) (variableTail : ¬ InvariantTail base x z)
    (leftBlocks : ¬ (headSaturated base).directed left z)
    (rightBlocks : ¬ (headSaturated base).directed right z) :
    ∃ leftBefore leftAfter rightBefore rightAfter,
      towardLeft = leftBefore ++ leftAfter ∧ towardRight = rightBefore ++ rightAfter ∧
      InvariantSpouseRoute base z leftAfter left ∧ InvariantSpouseRoute base z rightAfter right ∧
      (z :: leftAfter).Nodup ∧ (z :: rightAfter).Nodup := by
  obtain ⟨lb, la, leftShape, leftPath, leftSimple⟩ :=
    variable_tail_shortens_spouse_side mag balance acyclic ancestral leftPath simpleLeft arrow variableTail leftBlocks
  obtain ⟨rb, ra, rightShape, rightPath, rightSimple⟩ :=
    variable_tail_shortens_spouse_side mag balance acyclic ancestral rightPath simpleRight arrow variableTail rightBlocks
  exact ⟨lb, la, rb, ra, leftShape, rightShape, leftPath, rightPath, leftSimple, rightSimple⟩

#print axioms variable_tail_shortens_spouse_side
#print axioms variable_tail_replaces_spouse_center

end CtfLean.HeadSaturatedSpouseReplacement
