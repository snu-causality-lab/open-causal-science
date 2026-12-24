import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RecordedAugmentationSpouses

namespace CtfLean.RecordedAugmentationGeometry

open BowDownward LatentProjection MSeparation MaximalProjectionCompletion
open LEGMarkSelection LEGMarkEquivalence OrientationRuleRun OrientationRuleSaturation
open RecordedCircleCompletion RecordedCompletionPaths RecordedAugmentationSpouses

variable {V : Type} {base : Diagram V} {marks : Marks V}

theorem AugmentedSpouseRoute.split_at_member {s t z : V} {after : List V}
    (route : AugmentedSpouseRoute base marks s after t) (member : z ∈ after) :
    ∃ early late, after = early ++ z :: late ∧
      AugmentedSpouseRoute base marks s (early ++ [z]) z ∧ AugmentedSpouseRoute base marks z late t := by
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
theorem variable_tail_shortens_spouse_side (mag : BaseMAG base) (run : OrientationRun base marks) (sat : Saturated base marks)
    (balance : RecordedHeadBalance base marks) (acyclic : Acyclic (recordedHeadAugment base marks))
    {x z terminal : V} {side : List V} (path : AugmentedSpouseRoute base marks x side terminal)
    (simple : (x :: side).Nodup) (arrow : (recordedHeadAugment base marks).directed x z)
    (variableTail : ¬ marks.arrows x z)
    (noEndpointArrow : ¬ (recordedHeadAugment base marks).directed terminal z) :
    ∃ dropped kept, side = dropped ++ kept ∧
      AugmentedSpouseRoute base marks z kept terminal ∧ (z :: kept).Nodup := by
  classical
  by_cases included : z ∈ side
  · obtain ⟨before, after, shape, _, retained⟩ := AugmentedSpouseRoute.split_at_member path included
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
    have meets := (variable_tail_spouse_route_scan mag run sat balance path arrow variableTail
      includingZ).resolve_right noEndpointArrow
    obtain ⟨meeting, member, spouses⟩ := meets
    obtain ⟨before, after, shape, _, retained⟩ := AugmentedSpouseRoute.split_at_member path member
    refine ⟨before, meeting :: after, shape, .step (flipped_spouses spouses) retained, ?_⟩
    have sideSimple := (List.nodup_cons.mp simple).2
    rw [shape] at sideSimple
    refine List.nodup_cons.mpr ⟨fun mem => included (shape.symm ▸ List.mem_append_right _ mem), ?_⟩
    exact (List.nodup_append.mp sideSimple).2.1

/-- The two sides can be shortened simultaneously around the first
variable child of a collider. The same child occurs on both sides. -/
theorem variable_tail_replaces_spouse_center (mag : BaseMAG base) (run : OrientationRun base marks) (sat : Saturated base marks)
    (balance : RecordedHeadBalance base marks) (acyclic : Acyclic (recordedHeadAugment base marks))
    {x z left right : V} {towardLeft towardRight : List V}
    (leftPath : AugmentedSpouseRoute base marks x towardLeft left)
    (rightPath : AugmentedSpouseRoute base marks x towardRight right)
    (simpleLeft : (x :: towardLeft).Nodup) (simpleRight : (x :: towardRight).Nodup)
    (arrow : (recordedHeadAugment base marks).directed x z) (variableTail : ¬ marks.arrows x z)
    (leftBlocks : ¬ (recordedHeadAugment base marks).directed left z)
    (rightBlocks : ¬ (recordedHeadAugment base marks).directed right z) :
    ∃ leftBefore leftAfter rightBefore rightAfter,
      towardLeft = leftBefore ++ leftAfter ∧ towardRight = rightBefore ++ rightAfter ∧
      AugmentedSpouseRoute base marks z leftAfter left ∧ AugmentedSpouseRoute base marks z rightAfter right ∧
      (z :: leftAfter).Nodup ∧ (z :: rightAfter).Nodup := by
  obtain ⟨lb, la, leftShape, leftPath, leftSimple⟩ :=
    variable_tail_shortens_spouse_side mag run sat balance acyclic leftPath simpleLeft arrow variableTail leftBlocks
  obtain ⟨rb, ra, rightShape, rightPath, rightSimple⟩ :=
    variable_tail_shortens_spouse_side mag run sat balance acyclic rightPath simpleRight arrow variableTail rightBlocks
  exact ⟨lb, la, rb, ra, leftShape, rightShape, leftPath, rightPath, leftSimple, rightSimple⟩

theorem route_end_mem {s t : V} {after : List V}
    (path : AugmentedSpouseRoute base marks s after t) : t ∈ s :: after := by
  induction path with
  | here => exact List.mem_cons_self
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

theorem route_concat {s x t : V} {before after : List V}
    (initial : AugmentedSpouseRoute base marks s before x)
    (finish : AugmentedSpouseRoute base marks x after t) :
    AugmentedSpouseRoute base marks s (before ++ after) t := by
  induction initial with
  | here => exact finish
  | step spouse _ ih => exact .step spouse (ih finish)

theorem route_reverse {s t : V} {after : List V}
    (path : AugmentedSpouseRoute base marks s after t) :
    ∃ before, AugmentedSpouseRoute base marks t before s ∧ (s :: after).reverse = t :: before := by
  induction path with
  | here => exact ⟨[], .here _, rfl⟩
  | step spouse _ ih =>
    obtain ⟨before, reversed, shape⟩ := ih
    refine ⟨before ++ [_], route_concat reversed (.step (spouse.elim Or.inr Or.inl) (.here _)), ?_⟩
    simp only [List.reverse_cons, shape, List.cons_append]

theorem route_joins_outward {s x t : V} {left right : List V}
    (leftSide : AugmentedSpouseRoute base marks x left s)
    (rightSide : AugmentedSpouseRoute base marks x right t) :
    ∃ after, AugmentedSpouseRoute base marks s after t ∧ s :: after = left.reverse ++ x :: right := by
  obtain ⟨before, were, reversed⟩ := route_reverse leftSide
  refine ⟨before ++ right, route_concat were rightSide, ?_⟩
  rw [← List.cons_append, ← reversed]
  simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

def EndpointAncestor (graph : Diagram V) (s t x : V) : Prop :=
  Ancestor graph.directed x s ∨ Ancestor graph.directed x t

structure AugmentedInducingSpouseRoute (base : Diagram V) (marks : Marks V) (s t : V) (after : List V) : Prop where
  route : AugmentedSpouseRoute base marks s after t
  simple : (s :: after).Nodup
  ancestry : ∀ x ∈ s :: after, EndpointAncestor (recordedHeadAugment base marks) s t x

private theorem arrival_head_blocks {g : Diagram V} (acyclic : Acyclic g)
    (ancestral : ∀ x y, Spouses g x y → ¬ Ancestor g.directed x y ∧ ¬ Ancestor g.directed y x)
    {x y : V} {mark : Bool} (edge : markedEdge g x mark y true) : ¬ Ancestor g.directed y x := by
  rcases edge with ⟨_, _, dir⟩ | ⟨_, impossible, _⟩ | ⟨_, _, pair⟩
  · exact acyclic dir
  · cases impossible
  · exact (ancestral _ _ pair).2

private theorem last_collider_blocks_endpoint_ancestry {g : Diagram V} (acyclic : Acyclic g)
    (ancestral : ∀ x y, Spouses g x y → ¬ Ancestor g.directed x y ∧ ¬ Ancestor g.directed y x)
    {s t x y : V} {a b : Bool} {inside : List V}
    (walk : ColliderWalk g (EndpointAncestor g s t) x a y b inside)
    (starts : EndpointAncestor g s t x) (headStart : a = true) (finish : y = t)
    (reaches : Ancestor g.directed s t) : False := by
  induction walk with
  | single marks =>
    cases headStart
    cases finish
    have goesToT := starts.elim (fun reachesS => ancestor_trans reachesS reaches) id
    exact arrival_head_blocks acyclic ancestral (ScoredActiveSplices.flip_marked_edge marks) goesToT
  | prepend _ parent _ ih => exact ih parent rfl finish

private theorem inducing_walk_head_at_start {g : Diagram V} (acyclic : Acyclic g)
    (ancestral : ∀ x y, Spouses g x y → ¬ Ancestor g.directed x y ∧ ¬ Ancestor g.directed y x)
    {s t : V} {a b : Bool} {inside : List V}
    (walk : ColliderWalk g (EndpointAncestor g s t) s a t b inside)
    (longer : inside ≠ []) : a = true := by
  cases a with
  | true => rfl
  | false =>
    cases walk with
    | single => contradiction
    | @prepend s _ mid t b rest marks parent following =>
      have arrow : g.directed s mid := by
        rcases marks with ⟨_, _, edge⟩ | ⟨impossible, _, _⟩ | ⟨impossible, _, _⟩
        · exact edge
        · cases impossible
        · cases impossible
      have toT := parent.resolve_left (acyclic arrow)
      exact (last_collider_blocks_endpoint_ancestry acyclic ancestral following parent rfl rfl
        (ancestor_trans (.tail (.refl _) arrow) toT)).elim

private theorem collider_walk_map {g : Diagram V} {ok more : V → Prop}
    {x y : V} {a b : Bool} {inside : List V} (walk : ColliderWalk g ok x a y b inside)
    (implies : ∀ v, ok v → more v) : ColliderWalk g more x a y b inside := by
  induction walk with
  | single marks => exact .single marks
  | prepend marks here _ ih => exact .prepend marks (implies _ here) ih

private theorem path_to_walk_and_nodup {g : Diagram V} {ok : V → Prop}
    {s t : V} {a b : Bool} {inside : List V} (path : ColliderPath g ok s a t b inside) :
    ColliderWalk g ok s a t b inside ∧ (s :: (inside ++ [t])).Nodup := by
  induction path with
  | single distinct marks => exact ⟨.single marks, by simp [distinct]⟩
  | prepend nextDistinct endDistinct fresh marks admissible _ ih =>
    refine ⟨.prepend marks admissible ih.1, List.nodup_cons.mpr ⟨?_, ih.2⟩⟩
    simpa only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, not_false_eq_true, and_true, not_or] using
      And.intro nextDistinct (And.intro fresh endDistinct)

private theorem spouse_of_both_heads {g : Diagram V} {x y : V} (marks : markedEdge g x true y true) : Spouses g x y := by
  rcases marks with ⟨no, _, _⟩ | ⟨_, no, _⟩ | ⟨_, _, both⟩
  · cases no
  · cases no
  · exact both

private theorem route_of_walk {ok : V → Prop} {s t : V} {a b : Bool} {inside : List V}
    (walk : ColliderWalk (recordedHeadAugment base marks) ok s a t b inside) (starts : a = true) (ends : b = true) :
    AugmentedSpouseRoute base marks s (inside ++ [t]) t ∧ ∀ x ∈ inside, ok x := by
  induction walk with
  | single marks =>
    cases starts
    cases ends
    exact ⟨.step (spouse_of_both_heads marks) (.here _), by simp⟩
  | prepend marks center _ ih =>
    have rest := ih rfl ends
    refine ⟨.step (spouse_of_both_heads (starts ▸ marks)) rest.1, ?_⟩
    intro x member
    rcases List.mem_cons.mp member with rfl | later
    · exact center
    · exact rest.2 x later

theorem nonadjacent_inducing_path_has_spouse_route (acyclic : Acyclic (recordedHeadAugment base marks))
    (ancestral : ∀ x y, Spouses (recordedHeadAugment base marks) x y →
      ¬ Ancestor (recordedHeadAugment base marks).directed x y ∧ ¬ Ancestor (recordedHeadAugment base marks).directed y x)
    {s t : V} (absent : ¬ GraphAdj (recordedHeadAugment base marks) s t)
    (adj : projectedAdj (recordedHeadAugment base marks) s t) :
    ∃ after, AugmentedInducingSpouseRoute base marks s t after := by
  obtain ⟨a, b, inside, path⟩ := adj
  have ⟨walk, simple⟩ := path_to_walk_and_nodup path
  have longer : inside ≠ [] := by
    intro short
    subst inside
    apply absent
    cases path with
    | single _ marks =>
      rcases marks with ⟨_, _, edge⟩ | ⟨_, _, back⟩ | ⟨_, _, pair⟩
      · exact .inl edge
      · exact .inr (.inl back)
      · exact .inr (.inr pair)
  have starts := inducing_walk_head_at_start acyclic ancestral walk longer
  have reverse := collider_walk_map walk.reverse (fun _ ok => ok.elim Or.inr Or.inl :
    ∀ x, EndpointAncestor (recordedHeadAugment base marks) s t x → EndpointAncestor (recordedHeadAugment base marks) t s x)
  have ends := inducing_walk_head_at_start acyclic ancestral reverse
    (fun empty => longer (List.reverse_eq_nil_iff.mp empty))
  obtain ⟨route, valid⟩ := route_of_walk walk starts ends
  refine ⟨inside ++ [t], route, simple, ?_⟩
  intro x appears
  rcases List.mem_cons.mp appears with rfl | later
  · exact .inl (.refl _)
  · rcases List.mem_append.mp later with interior | last
    · exact valid x interior
    · cases List.mem_singleton.mp last
      exact .inr (.refl t)

private theorem last_spouse {s t : V} {after : List V} (route : AugmentedSpouseRoute base marks s after t)
    (separate : s ≠ t) : ∃ before ∈ s :: after, Spouses (recordedHeadAugment base marks) before t := by
  induction route with
  | here => exact (separate rfl).elim
  | @step x y rest t first following ih =>
    by_cases equal : y = t
    · subst y
      exact ⟨x, List.mem_cons_self, first⟩
    · obtain ⟨before, found, paired⟩ := ih equal
      exact ⟨before, List.mem_cons_of_mem _ found, paired⟩

theorem inducing_endpoints_incomparable {s t : V} {after : List V}
    (path : AugmentedInducingSpouseRoute base marks s t after) (separate : s ≠ t)
    (ancestral : ∀ x y, Spouses (recordedHeadAugment base marks) x y →
      ¬ Ancestor (recordedHeadAugment base marks).directed x y ∧ ¬ Ancestor (recordedHeadAugment base marks).directed y x) :
    ¬ Ancestor (recordedHeadAugment base marks).directed s t ∧ ¬ Ancestor (recordedHeadAugment base marks).directed t s := by
  constructor
  · intro reaches
    obtain ⟨x, seen, pair⟩ := last_spouse path.route separate
    have leads := (path.ancestry x seen).elim (fun towardS => ancestor_trans towardS reaches) id
    exact (ancestral x t pair).1 leads
  · intro reaches
    cases step : path.route with
    | here => exact separate rfl
    | @step x y rest t pair _ =>
      have first := path.ancestry y (List.mem_cons_of_mem _ List.mem_cons_self)
      have leads := first.elim id (fun towardT => ancestor_trans towardT reaches)
      exact (ancestral _ y pair).2 leads

#print axioms variable_tail_replaces_spouse_center
#print axioms nonadjacent_inducing_path_has_spouse_route

end CtfLean.RecordedAugmentationGeometry
