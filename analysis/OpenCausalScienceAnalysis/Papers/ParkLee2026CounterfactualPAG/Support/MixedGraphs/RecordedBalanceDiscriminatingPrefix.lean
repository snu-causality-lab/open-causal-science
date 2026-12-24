import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RecordedHeadBalanceCases

/-! In the remaining R4 balance case, the outside circle vertex cannot
send a recorded head into any collider-parent on the discriminating path. -/

namespace CtfLean.RecordedBalanceDiscriminatingPrefix

open BowDownward LatentProjection MSeparation
open LEGMarkSelection LEGMarkEquivalence
open OrientationRuleRun OrientationRuleSaturation RecordedCircleCompletion RecordedHeadBalanceCases

variable {V : Type} {base : Diagram V} {marks : Marks V}

private theorem swap_adj {g : Diagram V} {x y : V} (edge : GraphAdj g x y) : GraphAdj g y x :=
  edge.elim (fun direct => .inr (.inl direct)) fun r =>
    r.elim Or.inl (fun pair => .inr (.inr (pair.elim Or.inr Or.inl)))

private theorem parent_prefix_at {s p t q : V} {inside : List V}
    (route : ColliderParentPrefix marks t s inside p) (member : q ∈ inside) :
    ∃ earlier later, inside = earlier ++ q :: later ∧
      ColliderParentPrefix marks t s earlier q ∧ marks.arrows q t := by
  induction route with
  | edge => exact (List.not_mem_nil member).elim
  | @prepend s u rest p arr parent other suffix ih =>
    rcases List.mem_cons.mp member with eq | deeper
    · subst q
      exact ⟨[], rest, rfl, .edge arr, parent⟩
    · obtain ⟨earlier, later, form, initial, parentQ⟩ := ih deeper
      have sameHead : earlier.headD q = rest.headD p := by
        rw [form]
        cases earlier <;> rfl
      exact ⟨u :: earlier, later, congrArg (List.cons u) form,
        .prepend arr parent (sameHead.symm ▸ other) initial, parentQ⟩

private theorem append_fresh {nodes : List V} {z : V}
    (simple : nodes.Nodup) (fresh : z ∉ nodes) : (nodes ++ [z]).Nodup := by
  refine List.nodup_append.mpr ⟨simple, by simp, ?_⟩
  intro a occurs b onEnd
  cases List.mem_singleton.mp onEnd
  intro eq
  subst a
  exact fresh occurs

private theorem insert_before_target {s q t z : V} {past : List V}
    (simple : (s :: (past ++ [q,t])).Nodup) (fresh : z ∉ s :: (past ++ [q,t])) :
    (s :: (past ++ [q,z,t])).Nodup := by
  have extended := append_fresh simple fresh
  have perm : ((s :: (past ++ [q,t])) ++ [z]).Perm (s :: (past ++ [q,z,t])) := by
    simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using
      ((List.Perm.swap z t []).cons q |>.append_left past |>.cons s)
  exact perm.nodup_iff.mp extended

private theorem discarded_center {s p c t : V} {prior : List V}
    (simple : (s :: (prior ++ [p,c,t])).Nodup) : (s :: (prior ++ [p,t])).Nodup := by
  exact (((List.Sublist.refl [t]).cons c |>.cons_cons p).append_left prior |>.cons_cons s).nodup simple

/-- R4 can be rerun on a prefix ending at an old parent, if the outside
circle vertex provided a head into that parent. -/
theorem recorded_discrimination_excludes_head_into_spine (mag : BaseMAG base) (saturated : Saturated base marks)
    {s p c t z : V} {prior : List V} (failure : HeadBalanceFailure base marks t c z)
    (rule : DiscriminatingAntecedent base marks s p c t prior) :
    z ≠ s ∧ z ∉ prior ++ [p,c,t] ∧
      ∀ q ∈ prior ++ [p], ¬ marks.heads z q := by
  have chord := recorded_head_then_circle_shields saturated failure.distinct
    failure.incoming failure.next failure.circle
  have atZ := no_propagated_head_gives_circle saturated failure.incoming failure.circle failure.next failure.missing
  have distinctSource : z ≠ s := by
    intro eq
    subst z
    exact rule.nonadjacent (swap_adj chord)
  have distinctCenter : z ≠ c := by
    intro eq
    subst z
    rcases failure.next with arrow | reverse | pair
    · exact mag.acyclic _ _ arrow (.refl _)
    · exact mag.acyclic _ _ reverse (.refl _)
    · exact (mag.ancestral _ _ pair).1 (.refl _)
  have originalParents (q : V) (member : q ∈ prior ++ [p]) :
      ∃ past, ColliderParentPrefix marks t s past q ∧ marks.arrows q t ∧
        (s :: (past ++ [q,t])).Nodup ∧ past ⊆ prior := by
    rcases List.mem_append.mp member with inside | last
    · obtain ⟨earlier,later,split,route,parent⟩ := parent_prefix_at rule.prefixPath inside
      refine ⟨earlier,route,parent,?_,fun a seen => split.symm ▸ List.mem_append_left _ seen⟩
      have subseq : (earlier ++ [q,t]).Sublist (prior ++ [p,c,t]) := by
        rw [split,List.append_assoc]
        apply List.Sublist.append_left
        apply List.Sublist.cons_cons
        exact (((List.Sublist.refl [t]).cons c).cons p).trans (List.sublist_append_right later [p,c,t])
      exact (subseq.cons_cons s).nodup rule.simple
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨prior,rule.prefixPath,rule.parent,discarded_center rule.simple,fun _ h => h⟩
  have noParentsZ : z ∉ prior ++ [p] := fun appears => by
    obtain ⟨_,_,forced,_,_⟩ := originalParents z appears
    exact atZ.2 forced
  have nodesZ : z ∉ prior ++ [p,c,t] := by
    rw [show [p,c,t] = [p] ++ [c,t] by rfl, ← List.append_assoc]
    intro occurs
    rcases List.mem_append.mp occurs with earlier | atEnd
    · exact noParentsZ earlier
    · rcases List.mem_cons.mp atEnd with isCenter | isTarget
      · exact distinctCenter isCenter
      · exact failure.distinct.symm (List.mem_singleton.mp isTarget)
  refine ⟨distinctSource,nodesZ,?_⟩
  intro q appears head
  obtain ⟨past,earlier,parent,simple,contained⟩ := originalParents q appears
  have fresh : z ∉ s :: (past ++ [q,t]) := by
    intro member
    rcases List.mem_cons.mp member with eq | rest
    · exact distinctSource eq
    · rcases List.mem_append.mp rest with inPast | last
      · exact noParentsZ (List.mem_append_left _ (contained inPast))
      · rcases List.mem_cons.mp last with eq | endEq
        · exact noParentsZ (eq.symm ▸ appears)
        · exact failure.distinct.symm (List.mem_singleton.mp endEq)
  have changed : DiscriminatingAntecedent base marks s q z t past :=
    ⟨earlier,parent,head,swap_adj chord,insert_before_target simple fresh,rule.nonadjacent⟩
  by_cases collider : TripleCollider base q z t
  · exact saturated _ _ (.r4Collider changed atZ collider)
  · exact saturated _ _ (.r4Noncollider changed atZ collider)

#print axioms recorded_discrimination_excludes_head_into_spine

end CtfLean.RecordedBalanceDiscriminatingPrefix
