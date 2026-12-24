import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CoveredReversalAncestry

/-! The opposite orientation of a covered edge with equal spouse sets
is itself maximal. An inducing path can be restored to the middle MAG
by moving an internal new tail to its paired new head only if needed. -/

namespace CtfLean.CoveredReversalMaximality

open BowDownward LatentProjection MaximalProjectionCompletion MSeparation
open LEGMarkSelection CoveredMarkLegitimacy CoveredReversalPair CoveredReversalAncestry

variable {V : Type} {g : Diagram V} {a b : V}

private theorem flip_edge {h : Diagram V} {x y : V} {i j : Bool}
    (edge : markedEdge h x i y j) : markedEdge h y j x i := by
  rcases edge with ⟨rfl, rfl, fwd⟩ | ⟨rfl, rfl, rev⟩ | ⟨rfl, rfl, paired⟩
  · exact .inr (.inl ⟨rfl,rfl,fwd⟩)
  · exact .inl ⟨rfl,rfl,rev⟩
  · exact .inr (.inr ⟨rfl,rfl,paired.elim Or.inr Or.inl⟩)

private theorem keep_spouse {x y : V} (edge : Spouses g x y) :
    Spouses (markChanged g a b) x y :=
  edge.elim (fun fwd => .inl (.inl fwd)) (fun rev => .inr (.inl rev))

private theorem pair_in_middle : Spouses (markChanged g a b) a b :=
  .inl (.inr ⟨rfl,rfl⟩)

private theorem marked_edge_keeps_heads {x y : V} {i j : Bool}
    (edge : markedEdge (reverseCoveredArrow g a b) x i y j) :
    ∃ i' j', markedEdge (markChanged g a b) x i' y j' ∧
      (i = true → i' = true) ∧ (j = true → j' = true) := by
  rcases edge with ⟨rfl, rfl, kept | ⟨rfl,rfl⟩⟩ | ⟨rfl, rfl, kept | ⟨rfl,rfl⟩⟩ | ⟨rfl, rfl, old⟩
  · exact ⟨false,true,.inl ⟨rfl,rfl,kept⟩,id,id⟩
  · exact ⟨true,true,.inr (.inr ⟨rfl,rfl,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩),fun _ => rfl,id⟩
  · exact ⟨true,false,.inr (.inl ⟨rfl,rfl,kept⟩),id,id⟩
  · exact ⟨true,true,.inr (.inr ⟨rfl,rfl,pair_in_middle⟩),id,fun _ => rfl⟩
  · exact ⟨true,true,.inr (.inr ⟨rfl,rfl,keep_spouse old⟩),id,id⟩

private theorem head_at_new_tail (mag : BaseMAG g) (cover : CoveredDirectedEdge g a b)
    {x : V} {i : Bool} (edge : markedEdge (reverseCoveredArrow g a b) x i b true) :
    markedEdge (markChanged g a b) x i a true := by
  rcases edge with ⟨rfl, _, kept | ⟨_, impossible⟩⟩ | ⟨_, impossible, _⟩ | ⟨rfl, _, paired⟩
  · have old := ((cover.parents x).mp kept.1).resolve_right (fun eq => kept.2 ⟨eq,rfl⟩)
    exact .inl ⟨rfl,rfl,old,fun forbidden => endpoints_distinct mag cover forbidden.2⟩
  · exact (endpoints_distinct mag cover impossible.symm).elim
  · cases impossible
  · have old : Spouses g b x := paired.elim Or.inr Or.inl
    have moved := (cover.spouses x).mpr old
    exact .inr (.inr ⟨rfl,rfl,keep_spouse (moved.elim Or.inr Or.inl)⟩)

noncomputable section
open Classical

private def replaceIf (move : Prop) (replacement vertex : V) : V :=
  if move then replacement else vertex

private theorem move_marked_edge (mag : BaseMAG g) (cover : CoveredDirectedEdge g a b)
    {x y : V} {i j : Bool} (moveX moveY : Prop)
    (atX : moveX → x = b ∧ i = true) (atY : moveY → y = b ∧ j = true)
    (edge : markedEdge (reverseCoveredArrow g a b) x i y j) :
    ∃ i' j',
      markedEdge (markChanged g a b) (replaceIf moveX a x) i' (replaceIf moveY a y) j' ∧
        (i = true → i' = true) ∧ (j = true → j' = true) := by
  by_cases moveLeft : moveX
  · obtain ⟨sameX, trueI⟩ := atX moveLeft
    subst x
    subst i
    by_cases moveRight : moveY
    · obtain ⟨sameY, trueJ⟩ := atY moveRight
      subst y
      subst j
      rcases edge with ⟨maybe, _, _⟩ | ⟨_, maybe, _⟩ | ⟨_, _, paired⟩
      · cases maybe
      · cases maybe
      · exact ((mag.ancestral b b paired).1 (.refl b)).elim
    · refine ⟨true, j, ?_, id, id⟩
      simpa only [replaceIf, ite_eq_left moveLeft, ite_eq_right moveRight] using
        (flip_edge (head_at_new_tail mag cover (flip_edge edge)))
  · by_cases moveRight : moveY
    · obtain ⟨sameY, trueJ⟩ := atY moveRight
      subst y
      subst j
      refine ⟨i, true, ?_, id, id⟩
      simpa only [replaceIf, ite_eq_right moveLeft, ite_eq_left moveRight] using
        (head_at_new_tail mag cover edge)
    · simpa only [replaceIf, ite_eq_right moveLeft, ite_eq_right moveRight] using marked_edge_keeps_heads edge

private def repair (a b : V) (move : Prop) (interior : Bool) (x : V) : V :=
  replaceIf (move ∧ interior = true ∧ x = b) a x

private theorem repaired_collider_walk (mag : BaseMAG g) (cover : CoveredDirectedEdge g a b)
    {move : Prop} {before after : V → Prop} (admits : ∀ x, before x → after (repair a b move true x))
    {x y : V} {i j : Bool} {internal : List V}
    (path : ColliderPath (reverseCoveredArrow g a b) before x i y j internal) :
    ∀ firstIsInterior : Bool, (firstIsInterior = true → i = true) →
      ∃ i' j' rest, ColliderWalk (markChanged g a b) after
        (repair a b move firstIsInterior x) i' y j' rest ∧ (i = true → i' = true) := by
  induction path with
  | @single x y i j _ edge =>
    intro first head
    have transported := move_marked_edge mag cover (move ∧ first = true ∧ x = b) False
      (fun h => ⟨h.2.2, head h.2.1⟩) False.elim edge
    obtain ⟨i', j', positioned, remembers, _⟩ := transported
    exact ⟨i', j', [], .single (by simpa only [repair, replaceIf, ite_false] using positioned), remembers⟩
  | @prepend x middle y i j rest _ _ _ edge atMiddle _ ih =>
    intro first head
    have transported := move_marked_edge mag cover (move ∧ first = true ∧ x = b)
      (move ∧ true = true ∧ middle = b)
      (fun h => ⟨h.2.2, head h.2.1⟩) (fun h => ⟨h.2.2,rfl⟩) edge
    obtain ⟨i', midMark, positioned, remembers, keepsMid⟩ := transported
    have midFixed := keepsMid rfl
    subst midMark
    obtain ⟨openMark, last, remaining, walk, keepsOpen⟩ := ih true (fun _ => rfl)
    have openFixed := keepsOpen rfl
    subst openMark
    exact ⟨i', last, repair a b move true middle :: remaining,
      .prepend positioned (admits middle atMiddle) walk, remembers⟩

theorem covered_reverse_is_MAG (mag : BaseMAG g) (cover : CoveredDirectedEdge g a b) :
    BaseMAG (reverseCoveredArrow g a b) := by
  refine ⟨fun _ _ edge => covered_reverse_acyclic mag cover edge, covered_reverse_ancestral mag cover, ?_⟩
  intro s t projected
  let original (v : V) := Ancestor (DeleteArrow g a b) v s ∨ Ancestor (DeleteArrow g a b) v t
  let move := ¬ original b
  have preserves (v : V)
      (reachable : Ancestor (reverseCoveredArrow g a b).directed v s ∨
        Ancestor (reverseCoveredArrow g a b).directed v t) : original (repair a b move true v) := by
    by_cases atTail : v = b
    · subst v
      by_cases present : original b
      · simp [repair, replaceIf, move, present]
      · have fromHead : original a := by
          rcases reachable with left | right
          · rcases covered_reverse_ancestor mag cover left with stays | shifts
            · exact (present (.inl stays)).elim
            · exact .inl shifts.2
          · rcases covered_reverse_ancestor mag cover right with stays | shifts
            · exact (present (.inr stays)).elim
            · exact .inr shifts.2
        simpa [repair, replaceIf, move, present] using fromHead
    · have stays : original v := by
        rcases reachable with left | right
        · rcases covered_reverse_ancestor mag cover left with same | shifted
          · exact .inl same
          · exact (atTail shifted.1).elim
        · rcases covered_reverse_ancestor mag cover right with same | shifted
          · exact .inr same
          · exact (atTail shifted.1).elim
      simpa [repair, replaceIf, atTail] using stays
  obtain ⟨i, j, before, path⟩ := projected
  have distinct : s ≠ t := by cases path with
    | single h _ => exact h
    | prepend _ h _ _ _ _ => exact h
  obtain ⟨i', j', rest, rawWalk, _⟩ := repaired_collider_walk mag cover preserves path false
    (fun bad => Bool.noConfusion bad)
  have walk : ColliderWalk (markChanged g a b) original s i' t j' rest := by
    simpa [repair, replaceIf] using rawWalk
  obtain ⟨first, last, inside, restored, _, _⟩ := simplify_collider_walk walk distinct
  have middleProjected : projectedAdj (markChanged g a b) s t := ⟨first, last, inside, restored⟩
  have middleMAG := (covered_mark_change_is_legitimate mag cover).1
  exact (covered_reverse_intermediate_skeleton mag cover s t).mpr (middleMAG.maximal s t middleProjected)

theorem covered_reversal_legitimate (mag : BaseMAG g) (cover : CoveredDirectedEdge g a b) :
    BaseMAG (reverseCoveredArrow g a b) ∧ MarkovEquivalent g (reverseCoveredArrow g a b) := by
  have restored := covered_reverse_is_MAG mag cover
  have middle := covered_reversal_shares_intermediate_MAG mag cover restored
  exact ⟨restored, MarkovEquivalent.trans middle.2.1 (MarkovEquivalent.symm middle.2.2)⟩

#print axioms covered_reverse_is_MAG
#print axioms covered_reversal_legitimate

end
end CtfLean.CoveredReversalMaximality
