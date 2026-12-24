import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RecordedAugmentationGeometry

/-! A minimal inducing spouse route in the recorded head augmentation
would yield an inducing path in the original maximal ancestral graph. -/

namespace CtfLean.RecordedAugmentationMaximality

open BowDownward LatentProjection MSeparation MaximalProjectionCompletion FiniteExogenous
open LEGMarkSelection LEGMarkEquivalence ShortestDirectedRoutes OrientationRuleRun OrientationRuleSaturation
open RecordedCircleCompletion RecordedHeadBalance RecordedCompletionAncestry RecordedCompletionPaths
open RecordedAugmentationRoutes RecordedAugmentationSpouses RecordedAugmentationGeometry

variable {V : Type} {base : Diagram V} {marks : Marks V}

private theorem reachable_of_endpoint_ancestor {g : Diagram V} {s t x : V}
    (reaches : EndpointAncestor g s t x) : AncestorOfCondition g (HeadSaturatedRouteRank.Endpoint s t) x :=
  reaches.elim (fun e => ⟨s, .inl rfl, e⟩) (fun e => ⟨t, .inr rfl, e⟩)

private theorem endpoint_ancestor_of_route {g : Diagram V} {s t x endAt : V}
    (within : HeadSaturatedRouteRank.Endpoint s t endAt) (reaches : Ancestor g.directed x endAt) : EndpointAncestor g s t x := by
  rcases within with rfl | rfl
  · exact .inl reaches
  · exact .inr reaches

private theorem nonempty_route_back_to_base (mag : BaseMAG base) (run : OrientationRun base marks) {s t x y : V} {rest : List V}
    (route : AugmentedSpouseRoute base marks x (y :: rest) t)
    (reaches : ∀ v ∈ x :: y :: rest, EndpointAncestor base s t v) :
    ∃ inside, ColliderWalk base (EndpointAncestor base s t) x true t true inside := by
  have rebuild {start stop : V} {after : List V} (stem : AugmentedSpouseRoute base marks start after stop) :
      after ≠ [] → (∀ v ∈ start :: after, EndpointAncestor base s t v) →
      ∃ inside, ColliderWalk base (EndpointAncestor base s t) start true stop true inside := by
    induction stem with
    | here => intro impossible; exact (impossible rfl).elim
    | @step current next tail stop first remaining ih =>
      intro _ all
      have pair := augmented_pair_is_base_pair mag run first
      have marked : markedEdge base current true next true := .inr (.inr ⟨rfl, rfl, pair⟩)
      cases remaining with
      | here => exact ⟨[], .single marked⟩
      | step _ _ =>
        obtain ⟨inside, continuation⟩ := ih (by simp) (fun _ here => all _ (List.mem_cons_of_mem _ here))
        exact ⟨next :: inside,
          .prepend marked (all next (List.mem_cons_of_mem _ List.mem_cons_self)) continuation⟩
  exact rebuild route (by simp) reaches

private theorem lowest_rank_route_lifts (mag : BaseMAG base) (run : OrientationRun base marks) (sat : Saturated base marks)
    (balance : RecordedHeadBalance base marks)
    (acyclic : Acyclic (recordedHeadAugment base marks))
    (ancestral : ∀ x y, Spouses (recordedHeadAugment base marks) x y →
      ¬ Ancestor (recordedHeadAugment base marks).directed x y ∧ ¬ Ancestor (recordedHeadAugment base marks).directed y x)
    {s t : V} {after : List V} (distinct : s ≠ t)
    (path : AugmentedInducingSpouseRoute base marks s t after)
    (least : ∀ other, AugmentedInducingSpouseRoute base marks s t other →
      HeadSaturatedRouteRank.routeRank (recordedHeadAugment base marks) (HeadSaturatedRouteRank.Endpoint s t) (s :: after) ≤
        HeadSaturatedRouteRank.routeRank (recordedHeadAugment base marks) (HeadSaturatedRouteRank.Endpoint s t) (s :: other)) :
    ∀ v ∈ s :: after, EndpointAncestor base s t v := by
  classical
  intro v occurs
  by_cases source : v = s
  · subst v
    exact .inl (.refl s)
  by_cases sink : v = t
  · subst v
    exact .inr (.refl t)
  obtain ⟨way, goal, shortest⟩ := shortest_directed_route_exists (HeadSaturatedRouteRank.Endpoint s t)
    (reachable_of_endpoint_ancestor (path.ancestry v occurs))
  have travel := shortest.route
  cases travel with
  | here => exact (shortest.target.elim source sink).elim
  | @step _ next distance _ arrow remaining =>
    by_cases fixed : marks.arrows v next
    · have suffix := augmented_shortest_suffix_recorded balance run acyclic ancestral mag shortest arrow remaining
      have inBase := recorded_route_in_base mag run (.step fixed suffix)
      exact endpoint_ancestor_of_route shortest.target inBase.ancestor
    · have vInside : v ∈ after := (List.mem_cons.mp occurs).resolve_left source
      obtain ⟨earlier, later, form, initial, towardRight⟩ := AugmentedSpouseRoute.split_at_member path.route vInside
      obtain ⟨left, towardLeft, leftForm⟩ := route_reverse initial
      have pathForm : s :: after = left.reverse ++ v :: later := by
        have initialForm : s :: (earlier ++ [v]) = (v :: left).reverse := by
          rw [← leftForm, List.reverse_reverse]
        calc
          s :: after = (s :: (earlier ++ [v])) ++ later := by
            simp only [form, List.cons_append, List.append_assoc, List.nil_append]
          _ = left.reverse ++ v :: later := by
            simp only [initialForm, List.reverse_cons, List.append_assoc, List.singleton_append]
      have whole : (left.reverse ++ v :: later).Nodup := pathForm ▸ path.simple
      have leftSimple : (v :: left).Nodup := by
        have before : (left.reverse ++ [v]).Nodup := by
          have cut := List.sublist_append_left (left.reverse ++ [v]) later
          apply List.Sublist.nodup cut
          simpa only [List.append_assoc, List.singleton_append] using whole
        have flipped : (left.reverse ++ [v]).reverse.Nodup :=
          List.pairwise_reverse.mpr (before.imp (fun e => Ne.symm e))
        simpa only [List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.singleton_append] using flipped
      have rightSimple : (v :: later).Nodup := (List.nodup_append.mp whole).2.1
      obtain ⟨noST, noTS⟩ := inducing_endpoints_incomparable path distinct ancestral
      have noLeft : ¬ (recordedHeadAugment base marks).directed s next := by
        intro edge
        rcases shortest.target with destinationIsS | destinationIsT
        · exact acyclic edge (destinationIsS ▸ remaining.ancestor)
        · exact noST (destinationIsT ▸ ancestor_trans (.tail (.refl s) edge) remaining.ancestor)
      have noRight : ¬ (recordedHeadAugment base marks).directed t next := by
        intro edge
        rcases shortest.target with destinationIsS | destinationIsT
        · exact noTS (destinationIsS ▸ ancestor_trans (.tail (.refl t) edge) remaining.ancestor)
        · exact acyclic edge (destinationIsT ▸ remaining.ancestor)
      obtain ⟨ld, lk, rd, rk, leftShape, rightShape, leftRoute, rightRoute, lkSimple, rkSimple⟩ :=
        variable_tail_replaces_spouse_center mag run sat balance acyclic
          towardLeft towardRight leftSimple rightSimple arrow fixed noLeft noRight
      obtain ⟨newAfter, newRoute, newForm⟩ := route_joins_outward leftRoute rightRoute
      have replaced : (lk.reverse ++ next :: rk).Nodup :=
        HeadSaturatedRouteRank.replacement_is_simple (leftShape ▸ rightShape ▸ whole) lkSimple rkSimple
      have reaches : ∀ w ∈ s :: newAfter, EndpointAncestor (recordedHeadAugment base marks) s t w := by
        intro w appears
        rw [newForm] at appears
        rcases List.mem_append.mp appears with onLeft | onRight
        · apply path.ancestry
          rw [pathForm, leftShape]
          exact List.mem_append_left _ (List.mem_reverse.mpr
            (List.mem_append_right _ (List.mem_reverse.mp onLeft)))
        · rcases List.mem_cons.mp onRight with rfl | later
          · exact endpoint_ancestor_of_route shortest.target remaining.ancestor
          · apply path.ancestry
            rw [pathForm, rightShape]
            exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ later))
      have smaller := HeadSaturatedRouteRank.replacement_reduces_rank shortest remaining ld lk rd rk
      have bound := least newAfter ⟨newRoute, newForm.symm ▸ replaced, reaches⟩
      rw [newForm, pathForm, leftShape, rightShape] at bound
      exact (Nat.not_lt_of_ge bound smaller).elim

private theorem head_augmentation_maximal (mag : BaseMAG base) (run : OrientationRun base marks) (sat : Saturated base marks)
    (balance : RecordedHeadBalance base marks)
    (acyclic : Acyclic (recordedHeadAugment base marks))
    (ancestral : ∀ x y, Spouses (recordedHeadAugment base marks) x y →
      ¬ Ancestor (recordedHeadAugment base marks).directed x y ∧ ¬ Ancestor (recordedHeadAugment base marks).directed y x) :
    ∀ s t, projectedAdj (recordedHeadAugment base marks) s t → GraphAdj base s t := by
  intro s t inducing
  apply Classical.byContradiction
  intro absent
  obtain ⟨after, initial⟩ := nonadjacent_inducing_path_has_spouse_route acyclic ancestral
    (fun e => absent (augmentation_adjacency_in_base e)) inducing
  have different : s ≠ t := by
    obtain ⟨_, _, _, path⟩ := inducing
    cases path with
    | single unequal _ => exact unequal
    | prepend _ unequal _ _ _ _ => exact unequal
  let cost := HeadSaturatedRouteRank.routeRank (recordedHeadAugment base marks) (HeadSaturatedRouteRank.Endpoint s t)
  let possible (n : Nat) := ∃ tail, AugmentedInducingSpouseRoute base marks s t tail ∧ cost (s :: tail) = n
  obtain ⟨_, ⟨tail, path, rankValue⟩, minimal⟩ := nat_minimum
    (show ∃ n, possible n from ⟨_, after, initial, rfl⟩)
  have minimumBound : ∀ other, AugmentedInducingSpouseRoute base marks s t other → cost (s :: tail) ≤ cost (s :: other) := by
    intro other otherPath
    rw [rankValue]
    exact minimal _ ⟨other, otherPath, rfl⟩
  have ancestries := lowest_rank_route_lifts mag run sat balance acyclic ancestral different path minimumBound
  cases path with
  | mk route simple histories =>
    cases route with
    | here => exact different rfl
    | step first rest =>
      obtain ⟨_, old⟩ := nonempty_route_back_to_base mag run (.step first rest) ancestries
      obtain ⟨a, b, inside, inducingBase, _, _⟩ := simplify_collider_walk old different
      exact absent (mag.maximal s t ⟨a, b, inside, inducingBase⟩)

/-- Any collider-free DAG orientation of the actual recorded circle edges completes to a base MAG. -/
theorem recorded_circle_completion_is_MAG (mag : BaseMAG base) (finite : Enumerated V)
    (run : OrientationRun base marks) (sat : Saturated base marks) {circle : Diagram V}
    (dag : Acyclic circle) (pure : ∀ x y, ¬ circle.bidirected x y)
    (skeleton : ∀ x y, GraphAdj (recordedCircleSubdiagram base marks) x y ↔ GraphAdj circle x y) :
    BaseMAG (completeRecorded base marks circle) := by
  obtain ⟨acyclic,ancestral⟩ := recorded_completion_acyclic_ancestral mag finite run sat dag pure skeleton
  obtain ⟨augAcyclic,augAncestral⟩ := augmented_acyclic_ancestral mag finite run sat
  have balance := saturated_recorded_head_balance mag finite run sat
  have same := complete_recorded_skeleton pure skeleton
  refine ⟨fun _ _ edge => acyclic edge,ancestral,?_⟩
  intro s t inducing
  apply (same s t).mp
  apply Classical.byContradiction
  intro absent
  exact absent (head_augmentation_maximal mag run sat balance augAcyclic augAncestral s t
    (recorded_completion_inducing_reduces_to_head_augmentation mag run sat balance acyclic ancestral same absent inducing))

#print axioms recorded_circle_completion_is_MAG

end CtfLean.RecordedAugmentationMaximality
