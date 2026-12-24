import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.HeadSaturatedInducingSpouse
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LoyalCompletionBridge

/-! A lowest-rank head-saturated inducing path lifts to the original MAG. -/

namespace CtfLean.HeadSaturatedMaximality

open BowDownward LatentProjection MaximalProjectionCompletion MSeparation
open LEGMarkSelection LEGMarkEquivalence LoyalMAGCompletion InvariantMarkBalance
open LoyalHeadSaturatedPaths LoyalHeadSaturatedAncestry LoyalCompletionBridge ShortestDirectedRoutes
open HeadSaturatedSpouseScan HeadSaturatedSpouseReplacement HeadSaturatedRouteRank HeadSaturatedInducingSpouse

variable {V : Type} {base : Diagram V}

private theorem flipped_adj {g : Diagram V} {x y : V} (adj : GraphAdj g x y) : GraphAdj g y x := by
  rcases adj with direct | reverse | pair
  · exact .inr (.inl direct)
  · exact .inl reverse
  · exact .inr (.inr (pair.elim Or.inr Or.inl))

private theorem saturated_adj_in_base (mag : BaseMAG base) {s t : V}
    (adj : GraphAdj (headSaturated base) s t) : GraphAdj base s t := by
  rcases adj with forward | reverse | pair
  · exact forward.1
  · exact flipped_adj reverse.1
  · exact .inr (.inr (complete_spouses_are_invariant pair base mag (fun _ _ _ _ _ _ => Iff.rfl)))

private theorem reachable_of_endpoint_ancestor {g : Diagram V} {s t x : V}
    (reaches : EndpointAncestor g s t x) : AncestorOfCondition g (Endpoint s t) x :=
  reaches.elim (fun e => ⟨s, .inl rfl, e⟩) (fun e => ⟨t, .inr rfl, e⟩)

private theorem endpoint_ancestor_of_route {g : Diagram V} {s t x endAt : V}
    (within : Endpoint s t endAt) (reaches : Ancestor g.directed x endAt) : EndpointAncestor g s t x := by
  rcases within with rfl | rfl
  · exact .inl reaches
  · exact .inr reaches

private theorem nonempty_route_back_to_base (mag : BaseMAG base) {s t x y : V} {rest : List V}
    (route : InvariantSpouseRoute base x (y :: rest) t)
    (reaches : ∀ v ∈ x :: y :: rest, EndpointAncestor base s t v) :
    ∃ inside, ColliderWalk base (EndpointAncestor base s t) x true t true inside := by
  have rebuild {start stop : V} {after : List V} (stem : InvariantSpouseRoute base start after stop) :
      after ≠ [] → (∀ v ∈ start :: after, EndpointAncestor base s t v) →
      ∃ inside, ColliderWalk base (EndpointAncestor base s t) start true stop true inside := by
    induction stem with
    | here => intro impossible; exact (impossible rfl).elim
    | @step current next tail stop first remaining ih =>
      intro _ all
      have pair := complete_spouses_are_invariant first base mag (fun _ _ _ _ _ _ => Iff.rfl)
      have marked : markedEdge base current true next true := .inr (.inr ⟨rfl, rfl, pair⟩)
      cases remaining with
      | here => exact ⟨[], .single marked⟩
      | step _ _ =>
        obtain ⟨inside, continuation⟩ := ih (by simp) (fun _ here => all _ (List.mem_cons_of_mem _ here))
        exact ⟨next :: inside,
          .prepend marked (all next (List.mem_cons_of_mem _ List.mem_cons_self)) continuation⟩
  exact rebuild route (by simp) reaches

private theorem lowest_rank_route_lifts (mag : BaseMAG base) (balance : InvariantHeadBalance base)
    (acyclic : Acyclic (headSaturated base))
    (ancestral : ∀ x y, Spouses (headSaturated base) x y →
      ¬ Ancestor (headSaturated base).directed x y ∧ ¬ Ancestor (headSaturated base).directed y x)
    {s t : V} {after : List V} (distinct : s ≠ t)
    (path : InducingSpouseRoute base s t after)
    (least : ∀ other, InducingSpouseRoute base s t other →
      routeRank (headSaturated base) (Endpoint s t) (s :: after) ≤
        routeRank (headSaturated base) (Endpoint s t) (s :: other)) :
    ∀ v ∈ s :: after, EndpointAncestor base s t v := by
  classical
  intro v occurs
  by_cases source : v = s
  · subst v
    exact .inl (.refl s)
  by_cases sink : v = t
  · subst v
    exact .inr (.refl t)
  obtain ⟨way, goal, shortest⟩ := shortest_directed_route_exists (Endpoint s t)
    (reachable_of_endpoint_ancestor (path.ancestry v occurs))
  have travel := shortest.route
  cases travel with
  | here => exact (shortest.target.elim source sink).elim
  | @step _ next distance _ arrow remaining =>
    by_cases fixed : InvariantTail base v next
    · have suffix := saturated_shortest_suffix_invariant mag balance acyclic ancestral shortest arrow remaining
      have inBase := invariant_tail_route_is_shared (.step fixed suffix) base mag (fun _ _ _ _ _ _ => Iff.rfl)
      exact endpoint_ancestor_of_route shortest.target inBase.ancestor
    · have vInside : v ∈ after := (List.mem_cons.mp occurs).resolve_left source
      obtain ⟨earlier, later, form, initial, towardRight⟩ := InvariantSpouseRoute.split_at_member path.route vInside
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
      have noLeft : ¬ (headSaturated base).directed s next := by
        intro edge
        rcases shortest.target with destinationIsS | destinationIsT
        · exact acyclic edge (destinationIsS ▸ remaining.ancestor)
        · exact noST (destinationIsT ▸ ancestor_trans (.tail (.refl s) edge) remaining.ancestor)
      have noRight : ¬ (headSaturated base).directed t next := by
        intro edge
        rcases shortest.target with destinationIsS | destinationIsT
        · exact noTS (destinationIsS ▸ ancestor_trans (.tail (.refl t) edge) remaining.ancestor)
        · exact acyclic edge (destinationIsT ▸ remaining.ancestor)
      obtain ⟨ld, lk, rd, rk, leftShape, rightShape, leftRoute, rightRoute, lkSimple, rkSimple⟩ :=
        variable_tail_replaces_spouse_center mag balance acyclic ancestral
          towardLeft towardRight leftSimple rightSimple arrow fixed noLeft noRight
      obtain ⟨newAfter, newRoute, newForm⟩ := route_joins_outward leftRoute rightRoute
      have replaced : (lk.reverse ++ next :: rk).Nodup :=
        replacement_is_simple (leftShape ▸ rightShape ▸ whole) lkSimple rkSimple
      have reaches : ∀ w ∈ s :: newAfter, EndpointAncestor (headSaturated base) s t w := by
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
      have smaller := replacement_reduces_rank shortest remaining ld lk rd rk
      have bound := least newAfter ⟨newRoute, newForm.symm ▸ replaced, reaches⟩
      rw [newForm, pathForm, leftShape, rightShape] at bound
      exact (Nat.not_lt_of_ge bound smaller).elim

theorem head_saturated_maximal (mag : BaseMAG base) (balance : InvariantHeadBalance base)
    (acyclic : Acyclic (headSaturated base))
    (ancestral : ∀ x y, Spouses (headSaturated base) x y →
      ¬ Ancestor (headSaturated base).directed x y ∧ ¬ Ancestor (headSaturated base).directed y x) :
    HeadSaturatedMaximal base := by
  intro s t inducing
  apply Classical.byContradiction
  intro absent
  obtain ⟨after, initial⟩ := nonadjacent_inducing_path_has_spouse_route acyclic ancestral
    (fun e => absent (saturated_adj_in_base mag e)) inducing
  have different : s ≠ t := by
    obtain ⟨_, _, _, path⟩ := inducing
    cases path with
    | single unequal _ => exact unequal
    | prepend _ unequal _ _ _ _ => exact unequal
  let cost := routeRank (headSaturated base) (Endpoint s t)
  let possible (n : Nat) := ∃ tail, InducingSpouseRoute base s t tail ∧ cost (s :: tail) = n
  obtain ⟨_, ⟨tail, path, rankValue⟩, minimal⟩ := nat_minimum
    (show ∃ n, possible n from ⟨_, after, initial, rfl⟩)
  have minimumBound : ∀ other, InducingSpouseRoute base s t other → cost (s :: tail) ≤ cost (s :: other) := by
    intro other otherPath
    rw [rankValue]
    exact minimal _ ⟨other, otherPath, rfl⟩
  have ancestries := lowest_rank_route_lifts mag balance acyclic ancestral different path minimumBound
  cases path with
  | mk route simple histories =>
    cases route with
    | here => exact different rfl
    | step first rest =>
      obtain ⟨_, old⟩ := nonempty_route_back_to_base mag (.step first rest) ancestries
      obtain ⟨a, b, inside, inducingBase, _, _⟩ := simplify_collider_walk old different
      exact absent (mag.maximal s t ⟨a, b, inside, inducingBase⟩)

#print axioms head_saturated_maximal

end CtfLean.HeadSaturatedMaximality
