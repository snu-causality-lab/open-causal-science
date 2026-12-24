import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.HeadSaturatedSpouseReplacement

/-! A shorter directed route to an endpoint strictly reduces the rank
when a collider is replaced by its first directed child. -/

namespace CtfLean.HeadSaturatedRouteRank

open BowDownward LatentProjection MaximalProjectionCompletion MSeparation
open LoyalHeadSaturatedPaths HeadSaturatedSpouseScan ShortestDirectedRoutes

variable {V : Type} {base graph : Diagram V}

def Endpoint (s t x : V) : Prop := x = s ∨ x = t

noncomputable def rank (graph : Diagram V) (condition : V → Prop) (x : V) : Nat := by
  classical
  exact if reaches : AncestorOfCondition graph condition x then
    (Classical.choose (shortest_directed_route_exists condition reaches)).length else 0

theorem rank_eq_length {condition : V → Prop} {x t : V} {after : List V}
    (shortest : ShortestTo graph condition x after t) :
    rank graph condition x = after.length := by
  classical
  have reaches : AncestorOfCondition graph condition x := ⟨t, shortest.target, shortest.route.ancestor⟩
  unfold rank
  rw [dite_eq_left reaches]
  obtain ⟨goal, choice⟩ := Classical.choose_spec (shortest_directed_route_exists condition reaches)
  exact Nat.le_antisymm (choice.minimum after t shortest.route shortest.target)
    (shortest.minimum _ goal choice.route choice.target)

theorem rank_le_route_length {condition : V → Prop} {x t : V} {after : List V}
    (route : DirectedRoute graph.directed x after t) (within : condition t) :
    rank graph condition x ≤ after.length := by
  obtain ⟨xs, y, shortest⟩ := shortest_directed_route_exists condition ⟨t, within, route.ancestor⟩
  rw [rank_eq_length shortest]
  exact shortest.minimum after t route within

noncomputable def routeRank (graph : Diagram V) (condition : V → Prop) (nodes : List V) : Nat :=
  (nodes.map (fun x => rank graph condition x + 1)).sum

private theorem sum_reverse (xs : List Nat) : xs.reverse.sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [List.reverse_cons, List.sum_append, ih, Nat.add_comm]

theorem replacement_reduces_rank {condition : V → Prop} {x z t : V} {rest : List V}
    (shortest : ShortestTo graph condition x (z :: rest) t)
    (remaining : DirectedRoute graph.directed z rest t)
    (leftBefore leftAfter rightBefore rightAfter : List V) :
    routeRank graph condition (leftAfter.reverse ++ z :: rightAfter) <
    routeRank graph condition ((leftBefore ++ leftAfter).reverse ++ x :: (rightBefore ++ rightAfter)) := by
  have newRank := rank_le_route_length remaining shortest.target
  have old := rank_eq_length shortest
  simp only [routeRank, List.map_append, List.map_reverse, List.sum_append, List.map_cons,
    List.sum_cons, sum_reverse, List.length_cons] at old ⊢
  omega

theorem route_end_mem {s t : V} {after : List V}
    (path : InvariantSpouseRoute base s after t) : t ∈ s :: after := by
  induction path with
  | here => exact List.mem_cons_self
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

theorem route_concat {s x t : V} {before after : List V}
    (initial : InvariantSpouseRoute base s before x)
    (finish : InvariantSpouseRoute base x after t) :
    InvariantSpouseRoute base s (before ++ after) t := by
  induction initial with
  | here => exact finish
  | step spouse _ ih => exact .step spouse (ih finish)

theorem route_reverse {s t : V} {after : List V}
    (path : InvariantSpouseRoute base s after t) :
    ∃ before, InvariantSpouseRoute base t before s ∧ (s :: after).reverse = t :: before := by
  induction path with
  | here => exact ⟨[], .here _, rfl⟩
  | step spouse _ ih =>
    obtain ⟨before, reversed, shape⟩ := ih
    refine ⟨before ++ [_], route_concat reversed (.step (spouse.elim Or.inr Or.inl) (.here _)), ?_⟩
    simp only [List.reverse_cons, shape, List.cons_append]

theorem route_joins_outward {s x t : V} {left right : List V}
    (leftSide : InvariantSpouseRoute base x left s)
    (rightSide : InvariantSpouseRoute base x right t) :
    ∃ after, InvariantSpouseRoute base s after t ∧ s :: after = left.reverse ++ x :: right := by
  obtain ⟨before, were, reversed⟩ := route_reverse leftSide
  refine ⟨before ++ right, route_concat were rightSide, ?_⟩
  rw [← List.cons_append, ← reversed]
  simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

theorem replacement_is_simple {x z : V} {leftBefore leftAfter rightBefore rightAfter : List V}
    (original : ((leftBefore ++ leftAfter).reverse ++ x :: (rightBefore ++ rightAfter)).Nodup)
    (left : (z :: leftAfter).Nodup) (right : (z :: rightAfter).Nodup) :
    (leftAfter.reverse ++ z :: rightAfter).Nodup := by
  refine List.nodup_append.mpr ⟨List.pairwise_reverse.mpr ((List.nodup_cons.mp left).2.imp (fun e => Ne.symm e)),
    right, ?_⟩
  intro a onLeft b onRight
  rcases List.mem_cons.mp onRight with atCenter | later
  · subst b
    intro atCenter
    subst a
    exact (List.nodup_cons.mp left).1 (List.mem_reverse.mp onLeft)
  · have fullLeft : a ∈ (leftBefore ++ leftAfter).reverse :=
      List.mem_reverse.mpr (List.mem_append_right _ (List.mem_reverse.mp onLeft))
    have fullRight : b ∈ x :: (rightBefore ++ rightAfter) :=
      List.mem_cons_of_mem _ (List.mem_append_right _ later)
    exact (List.nodup_append.mp original).2.2 a fullLeft b fullRight

#print axioms replacement_reduces_rank
#print axioms route_joins_outward
#print axioms replacement_is_simple

end CtfLean.HeadSaturatedRouteRank
