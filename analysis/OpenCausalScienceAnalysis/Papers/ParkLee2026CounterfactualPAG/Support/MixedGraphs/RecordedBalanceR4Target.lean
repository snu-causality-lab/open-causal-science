import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RecordedBalanceSpineAdjacency

/-! The last-writer balance argument for the head at an R4 collider
that comes from the target of the discriminating path. -/

namespace CtfLean.RecordedBalanceR4Target

open BowDownward LatentProjection MSeparation
open LEGMarkSelection LEGMarkEquivalence
open InvariantDiscriminatingPrefix P1DiscriminatingAdjacency
open OrientationRuleRun OrientationRuleSaturation SaturatedMarkDiscrimination
open RecordedCircleCompletion RecordedHeadBalanceCases RecordedBalanceDiscriminatingPrefix RecordedBalanceSpineAdjacency

variable {V : Type} {base : Diagram V} {marks : Marks V}

private theorem flip_adj {g : Diagram V} {x y : V} (edge : GraphAdj g x y) : GraphAdj g y x :=
  edge.elim (fun direct => .inr (.inl direct)) fun r =>
    r.elim Or.inl (fun pair => .inr (.inr (pair.elim Or.inr Or.inl)))

private theorem head_adj {g : Diagram V} {x y : V} (head : HeadInto g x y) : GraphAdj g x y :=
  head.elim Or.inl (fun pair => .inr (.inr pair))

private theorem different_of_adjacency (mag : BaseMAG base) {x y : V} (edge : GraphAdj base x y) : x ≠ y := by
  intro same
  subst y
  rcases edge with ab | ba | pair
  · exact mag.acyclic _ _ ab (.refl _)
  · exact mag.acyclic _ _ ba (.refl _)
  · exact (mag.ancestral _ _ pair).1 (.refl _)

private theorem close_tail_head (mag : BaseMAG base) (run : OrientationRun base marks)
    (sat : Saturated base marks) {x w y : V}
    (first : marks.arrows x w) (second : marks.heads w y) (edge : GraphAdj base x y) :
    marks.heads x y := by
  apply Classical.byContradiction
  intro missing
  have sound := orientation_run_marks_sound mag run
  have reflection : MarkovEquivalent base base := fun _ _ _ _ _ _ => Iff.rfl
  have hit := P1OrientationSupport.invariant_tail_then_head mag (sound.2.1 _ _ first) (sound.1 _ _ second) edge
  have prohibits (tail : marks.arrows y x) : False :=
    actual_arrow_excludes_head mag (sound.2.1 _ _ tail base mag reflection) (hit base mag reflection)
  exact sat _ _ (.r2TailHead first second edge ⟨missing, prohibits⟩)

private theorem close_head_tail (mag : BaseMAG base) (run : OrientationRun base marks)
    (sat : Saturated base marks) {x w y : V}
    (first : marks.heads x w) (second : marks.arrows w y) (edge : GraphAdj base x y) :
    marks.heads x y := by
  apply Classical.byContradiction
  intro missing
  have sound := orientation_run_marks_sound mag run
  have reflection : MarkovEquivalent base base := fun _ _ _ _ _ _ => Iff.rfl
  have hit := P1OrientationSupport.invariant_head_then_tail mag (sound.1 _ _ first) (sound.2.1 _ _ second) edge
  have prohibits (tail : marks.arrows y x) : False :=
    actual_arrow_excludes_head mag (sound.2.1 _ _ tail base mag reflection) (hit base mag reflection)
  exact sat _ _ (.r2HeadTail first second edge ⟨missing, prohibits⟩)

private theorem invariant_prefix (mag : BaseMAG base) (run : OrientationRun base marks)
    {s t p : V} {prior : List V} (path : ColliderParentPrefix marks t s prior p) :
    InvariantParentColliderPrefix base t s prior p := by
  have sound := orientation_run_marks_sound mag run
  induction path with
  | edge first => exact .edge (sound.1 _ _ first)
  | prepend first parent last _ ih =>
    exact .prepend (sound.1 _ _ first) (sound.2.1 _ _ parent) (sound.1 _ _ last) ih

private theorem source_nonadjacent_center (mag : BaseMAG base) (run : OrientationRun base marks)
    (sat : Saturated base marks) {s p c t z : V} {prior : List V}
    (failure : HeadBalanceFailure base marks t c z) (rule : DiscriminatingAntecedent base marks s p c t prior)
    (intoC : marks.heads p c) (intoT : marks.heads c t)
    (sourceCircle : marks.circleAt s z) (sourceAdj : GraphAdj base s z) : ¬ GraphAdj base s c := by
  intro between
  have chord := recorded_head_then_circle_shields sat failure.distinct failure.incoming failure.next failure.circle
  have atChord := no_propagated_head_gives_circle sat failure.incoming failure.circle failure.next failure.missing
  have sound := orientation_run_marks_sound mag run
  have sourceTarget : s ≠ t := by
    intro eq
    subst t
    exact (List.nodup_cons.mp rule.simple).1
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  by_cases capture : marks.heads s c
  · exact sat _ _ (.r3 capture failure.incoming sourceTarget rule.nonadjacent
      sourceAdj chord (flip_adj failure.next) sourceCircle atChord failure.circle)
  · have child : marks.arrows c s := by
      apply Classical.byContradiction
      intro noChild
      exact sat _ _ (.r1 failure.incoming (flip_adj between) sourceTarget.symm
        (fun e => rule.nonadjacent (flip_adj e)) ⟨capture,noChild⟩)
    exact discriminating_source_cannot_be_child_of_center mag
      (invariant_prefix mag run (add_final_spouse rule.prefixPath rule.parent intoC rule.toParent))
      (sound.1 _ _ intoT) (sound.1 _ _ failure.incoming) sourceTarget rule.nonadjacent (sound.2.1 _ _ child)

private theorem adjacency_past_parent (mag : BaseMAG base) (run : OrientationRun base marks)
    (sat : Saturated base marks) {r q c z : V} (distinct : r ≠ c) (arrives : marks.heads r q)
    (adjQC : GraphAdj base q c) (adjQZ : GraphAdj base q z) (adjRZ : GraphAdj base r z)
    (adjCZ : GraphAdj base c z) (circle : marks.circleAt c z) (noHead : ¬ marks.heads z q)
    (priorBalance : marks.arrows q c → marks.circleAt z q → marks.heads r z) :
    GraphAdj base r c := by
  apply Classical.byContradiction
  intro absent
  have noRZ : ¬ marks.heads r z := fun head => absent
    (recorded_head_then_circle_shields sat distinct head (flip_adj adjCZ) circle)
  have noZR : ¬ marks.arrows z r := fun arrow =>
    noHead (close_tail_head mag run sat arrow arrives (flip_adj adjQZ))
  have noQZ : ¬ marks.arrows q z := fun arrow =>
    noRZ (close_head_tail mag run sat arrives arrow adjRZ)
  by_cases received : marks.heads c q
  · exact sat _ _ (.r3 arrives received distinct absent adjRZ adjCZ (flip_adj adjQZ)
      ⟨noRZ,noZR⟩ circle ⟨noHead,noQZ⟩)
  · have parent : marks.arrows q c := by
      apply Classical.byContradiction
      intro missing
      exact sat _ _ (.r1 arrives adjQC distinct absent ⟨received,missing⟩)
    exact noRZ (priorBalance parent ⟨noHead,noQZ⟩)

private theorem spine_neighbors_center (mag : BaseMAG base) (run : OrientationRun base marks)
    (sat : Saturated base marks) {first c z : V} {after : List V}
    (route : RecordedSpouseRoute marks first after c) (adjCZ : GraphAdj base c z)
    (circle : marks.circleAt c z) (neighbors : ∀ q ∈ first :: after, GraphAdj base q z)
    (excluded : ∀ q ∈ first :: after, ¬ marks.heads z q)
    (earlierBalance : ∀ r q, marks.arrows q c → r ≠ z → marks.heads r q →
      GraphAdj base q z → marks.circleAt z q → marks.heads r z) :
    ∀ q ∈ first :: after, q ≠ c → GraphAdj base q c := by
  generalize atEnd : c = stop at route
  induction route with
  | here atEnd =>
    intro q seen different
    exact (different (List.mem_singleton.mp seen)).elim
  | @step start next rest stop forward _ suffix ih =>
    subst stop
    intro q seen diff
    rcases List.mem_cons.mp seen with rfl | later
    · have respects := orientation_run_respects_marks mag run
      by_cases nextIsCenter : next = c
      · exact nextIsCenter ▸ head_adj (respects.heads _ _ forward)
      · have near := ih
            (fun x seen => neighbors x (List.mem_cons_of_mem _ seen))
            (fun x seen => excluded x (List.mem_cons_of_mem _ seen))
            rfl next List.mem_cons_self nextIsCenter
        have firstAdj := neighbors q List.mem_cons_self
        have nextAdj := neighbors next (List.mem_cons_of_mem _ List.mem_cons_self)
        exact adjacency_past_parent mag run sat diff forward near nextAdj firstAdj adjCZ circle
          (excluded next (List.mem_cons_of_mem _ List.mem_cons_self))
          (fun parent atNext => earlierBalance q next parent (different_of_adjacency mag firstAdj)
            forward nextAdj atNext)
    · exact ih (fun x seen => neighbors x (List.mem_cons_of_mem _ seen))
        (fun x seen => excluded x (List.mem_cons_of_mem _ seen)) rfl q later diff

theorem R4_target_balance_failure_has_earlier_center (mag : BaseMAG base) (run : OrientationRun base marks)
    (sat : Saturated base marks) {s p c t z : V} {prior : List V}
    (failure : HeadBalanceFailure base marks t c z) (rule : DiscriminatingAntecedent base marks s p c t prior)
    (intoC : marks.heads p c) (intoT : marks.heads c t)
    (earlierBalance : ∀ r q, marks.arrows q c → r ≠ z → marks.heads r q →
      GraphAdj base q z → marks.circleAt z q → marks.heads r z) : False := by
  obtain ⟨sourceAdj, adjacentSpine⟩ := recorded_discrimination_spine_adjacent_to_circle mag sat failure rule intoC
  obtain ⟨zNotSource, _, excludesSpine⟩ := recorded_discrimination_excludes_head_into_spine mag sat failure rule
  have extended := add_final_spouse rule.prefixPath rule.parent intoC rule.toParent
  have afterNonempty : prior ++ [p] ≠ [] := by simp
  have sourceTarget : s ≠ t := by
    intro eq
    subst t
    exact (List.nodup_cons.mp rule.simple).1
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have sourceCenter : s ≠ c := by
    intro eq
    subst c
    exact (List.nodup_cons.mp rule.simple).1
      (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have chord := recorded_head_then_circle_shields sat failure.distinct failure.incoming failure.next failure.circle
  have atChord := no_propagated_head_gives_circle sat failure.incoming failure.circle failure.next failure.missing
  generalize shape : prior ++ [p] = spine at extended afterNonempty adjacentSpine excludesSpine
  cases spine with
  | nil => exact (afterNonempty rfl).elim
  | cons first rest =>
    cases extended with
    | prepend intoFirst _ reverse remaining =>
      have firstAdj := adjacentSpine first List.mem_cons_self
      have atSourceEdge : marks.circleAt s z :=
        ⟨fun head => rule.nonadjacent (recorded_head_then_circle_shields sat sourceTarget head
          (flip_adj chord) atChord),
          fun arrow => excludesSpine first List.mem_cons_self
            (close_tail_head mag run sat arrow intoFirst (flip_adj firstAdj))⟩
      have missingSC := source_nonadjacent_center mag run sat failure rule intoC intoT atSourceEdge sourceAdj
      have atCenterEdge : marks.circleAt c z :=
        ⟨fun head => missingSC (flip_adj (recorded_head_then_circle_shields sat sourceCenter.symm head
          (flip_adj sourceAdj) atSourceEdge)),
          fun arrow => failure.circle.1 (recorded_arrow_has_head run arrow)⟩
      have neighbors (q : V) (member : q ∈ first :: (rest ++ [c])) : GraphAdj base q z := by
        change q ∈ (first :: rest) ++ [c] at member
        rcases List.mem_append.mp member with earlier | last
        · exact adjacentSpine q earlier
        · exact (List.mem_singleton.mp last).symm ▸ failure.next
      have excludes (q : V) (member : q ∈ first :: (rest ++ [c])) : ¬ marks.heads z q := by
        change q ∈ (first :: rest) ++ [c] at member
        rcases List.mem_append.mp member with earlier | last
        · exact excludesSpine q earlier
        · exact (List.mem_singleton.mp last).symm ▸ failure.circle.1
      apply missingSC
      by_cases isCenter : first = c
      · exact isCenter ▸ head_adj ((orientation_run_respects_marks mag run).heads _ _ intoFirst)
      · have route := prefix_backbone remaining reverse
        have firstCenter := spine_neighbors_center mag run sat route failure.next atCenterEdge
          neighbors excludes earlierBalance first List.mem_cons_self isCenter
        exact adjacency_past_parent mag run sat sourceCenter intoFirst firstCenter firstAdj sourceAdj
          failure.next atCenterEdge (excludesSpine first List.mem_cons_self)
          (fun parent circle => earlierBalance s first parent zNotSource.symm intoFirst firstAdj circle)

#print axioms R4_target_balance_failure_has_earlier_center

end CtfLean.RecordedBalanceR4Target
