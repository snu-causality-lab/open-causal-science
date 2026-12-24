import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelOrientedRows

/-! An active route through the mediator's own bucket supplies a first
internal directed edge, followed by a suffix with no natural assignment.
In the downstream shared-bucket case it instead supplies a replacement
terminal before that bucket. -/

namespace CtfLean.PAGParallelActiveRoutes

open IntrinsicSinks PAGParallelAncestry PAGParallelRefinementProvenance
open PAGBucketReachability PAGParallelOrientedRows

variable {V Bucket : Type} {Value : V → Type} {k : Nat}
variable {bucket : V → Bucket} {possible : V → V → Prop}

def UniformIncoming (bucket : V → Bucket) (possible : V → V → Prop) : Prop :=
  ∀ parent old next, bucket parent ≠ bucket old → bucket old = bucket next →
    possible parent old → possible parent next

abbrev ReceivingVertices (query : ParallelQuery Value k) : V → Prop :=
  fun x => x ≠ query.treatment ∧ query.sourceAt x = none

/-- Take the last vertex (w) of the initial bucket segment of a simple
active route. The later possible route avoids all assigned vertices. -/
def InternalActiveRoute (query : ParallelQuery Value k) (bucket : V → Bucket)
    (possible : V → V → Prop) (j : V) : Prop :=
  ∃ w, w ≠ j ∧ ReachWithin possible
    (fun x => ActiveVertices query j x ∧ bucket x = bucket j) j w ∧
    (w = query.outcome ∨ ImmediateExit bucket possible (ReceivingVertices query) w query.outcome)

theorem first_edge {rel : V → V → Prop} {start finish : V} (path : Walk rel start finish) :
    start = finish ∨ ∃ first, rel start first ∧ Walk rel first finish := by
  induction path with
  | refl => exact .inl rfl
  | tail earlier edge ih =>
    rcases ih with rfl | ⟨onward, first, rest⟩
    · exact .inr ⟨_, edge, .refl _⟩
    · exact .inr ⟨onward, first, rest.tail edge⟩

theorem reach_after_rank {graph : WorldTerms.Graph V} {allowed : V → Prop} {r a b : V}
    (higher : graph.rank r < graph.rank a) (route : ReachWithin graph.parent allowed a b) :
    ReachWithin graph.parent (fun x => allowed x ∧ x ≠ r) a b := by
  obtain ⟨start, walk⟩ := route
  induction walk with
  | refl =>
    exact ReachWithin.refl ⟨start, fun same => Nat.lt_irrefl _ (same ▸ higher)⟩
  | tail earlier edge ih =>
    have rank_le := earlier.rank_le graph.rank (fun _ _ step => Nat.le_of_lt (graph.parentBefore step.1))
    have afterward := Nat.lt_trans (Nat.lt_of_lt_of_le higher rank_le) (graph.parentBefore edge.1)
    exact ih.tail edge.1 ⟨edge.2, fun same => Nat.lt_irrefl _ (same ▸ afterward)⟩

variable (query : ParallelQuery Value k)

/-- The directed edge eligible for a bow leaves the selected mediator
inside its original bucket. The whole directed suffix after that edge
avoids both the treatment and every assigned mediator. -/
theorem selected_internal_route_has_first_edge {graph : WorldTerms.Graph V}
    {selected : V → Prop} {j : V}
    (orientation : BucketOrientation bucket possible graph.parent selected)
    (selectJ : selected j) (route : InternalActiveRoute query bucket possible j) :
    ∃ z, bucket z = bucket j ∧ graph.parent j z ∧
      ReachWithin graph.parent (ReceivingVertices query) z query.outcome := by
  obtain ⟨w, different, previous, after⟩ := route
  have internal := reaches_inside_source_bucket orientation selectJ previous
  obtain ⟨z, first, remaining⟩ := (first_edge internal.2).resolve_left different.symm
  have firstStep : graph.parent j z := first.1
  have rest : ReachWithin graph.parent (fun x => ActiveVertices query j x ∧ bucket x = bucket j) z w :=
    ⟨first.2, remaining⟩
  have byExit : ReachWithin graph.parent (ReceivingVertices query) z w :=
    (reach_after_rank (graph.parentBefore firstStep) rest).weaken
      (fun _ keep => ⟨keep.1.1.1, keep.1.1.2.resolve_right keep.2⟩)
  have suffix : ReachWithin graph.parent (ReceivingVertices query) w query.outcome := by
    rcases after with rfl | ⟨keep, entry, outside, edge, later⟩
    · exact ReachWithin.refl ⟨query.distinct, query.outcomeUnassigned⟩
    · exact reaches_after_immediate_exit orientation keep edge outside later
  exact ⟨z, first.2.2, firstStep, byExit.trans suffix⟩

private theorem first_bucket_entry {allowed : V → Prop} {s t : V} {target : Bucket}
    (outside : bucket s ≠ target) (inside : bucket t = target)
    (route : ReachWithin possible allowed s t) :
    ∃ p q, bucket p ≠ target ∧ bucket q = target ∧ possible p q ∧
      ReachWithin possible (fun x => allowed x ∧ bucket x ≠ target) s p := by
  classical
  obtain ⟨start, walk⟩ := route
  have earliest : (∃ p q, bucket p ≠ target ∧ bucket q = target ∧ possible p q ∧
      ReachWithin possible (fun x => allowed x ∧ bucket x ≠ target) s p) ∨
      ReachWithin possible (fun x => allowed x ∧ bucket x ≠ target) s t := by
    clear inside
    induction walk with
    | refl => exact .inr (ReachWithin.refl ⟨start, outside⟩)
    | @tail prev last earlier edge ih =>
      rcases ih with found | before
      · exact .inl found
      · by_cases enter : bucket last = target
        · exact .inl ⟨prev, last, before.target.2, enter, edge.1, before⟩
        · exact .inr (before.tail edge.1 ⟨edge.2, enter⟩)
  exact earliest.resolve_right (fun never => never.target.2 inside)

/-- Entering a downstream bucket can bypass the original mediator.
The last assignment before entry becomes an active terminal in a
different bucket. If there is no assignment, the receiving route survives. -/
theorem last_assignment_replacement
    (incoming : UniformIncoming bucket possible) {v j : V} {source : Fin k}
    (upstream : bucket v ≠ bucket j) (first : ActiveSourceReach query possible v j source)
    (internal : InternalActiveRoute query bucket possible j) :
    ReceivingReach query possible v ∨
      ∃ i index, bucket i ≠ bucket j ∧ ActiveSourceReach query possible v i index := by
  obtain ⟨w, different, localPath, tail⟩ := internal
  have activeSuffix : ReachWithin possible (ReceivingVertices query) w query.outcome := by
    rcases tail with rfl | ⟨keep, entry, _, edge, after⟩
    · exact ReachWithin.refl ⟨query.distinct, query.outcomeUnassigned⟩
    · exact ((ReachWithin.refl keep).tail edge after.1).trans after
  obtain ⟨p, q, beforeBucket, intoBucket, entry, earlier⟩ :=
    first_bucket_entry upstream rfl first.2.1
  have jump : possible p w :=
    incoming p q w (fun same => beforeBucket (same.trans intoBucket)) (intoBucket.trans localPath.target.2.symm) entry
  rcases last_assignment_cases (assigned := fun x => query.sourceAt x ≠ none) earlier with noAssignment |
    ⟨i, assigned, prefixRoute, activePrefix⟩
  · have receiving : ReachWithin possible (ReceivingVertices query) v p :=
      noAssignment.weaken (fun _ keep => ⟨keep.1.1, Classical.byContradiction keep.2⟩)
    exact .inl ((receiving.tail jump activeSuffix.1).trans activeSuffix)
  · cases chosen : query.sourceAt i with
    | none => exact (assigned chosen).elim
    | some index =>
      have before : ReachWithin possible (ActiveVertices query i) i p :=
        activePrefix.weaken (fun _ keep => ⟨keep.1.1, keep.2.imp Classical.byContradiction id⟩)
      have after : ReachWithin possible (ActiveVertices query i) w query.outcome :=
        activeSuffix.weaken (fun _ keep => ⟨keep.1, .inl keep.2⟩)
      exact .inr ⟨i, index, prefixRoute.target.2, chosen, prefixRoute.weaken (fun _ keep => keep.1),
        (before.tail jump after.1).trans after⟩

variable [DecidableEq V] {compatible : WorldTerms.Graph V → Prop}

/-- The downstream internal-route branch is reduced in one step to a
receiving/source or a different-bucket source/source contrast. -/
theorem downstream_internal_route_retains_rows
    (choose : SelectedOrientations bucket possible compatible) (connected : BucketConnected bucket possible)
    (incoming : UniformIncoming bucket possible) {v j h : V} {source other : Fin k}
    (treatmentOutside : bucket query.treatment ≠ bucket v) (treatmentParent : possible query.treatment v)
    (downstream : bucket v ≠ bucket j) (oneBucket : bucket j = bucket h)
    (first : ActiveSourceReach query possible v j source) (second : ActiveSourceReach query possible v h other)
    (different : query.hardSource source ≠ query.hardSource other)
    (fromReceiver : query.hardReceiving ≠ query.hardSource source)
    (internal : InternalActiveRoute query bucket possible j) :
    ∃ graph, compatible graph ∧ TwoRetainedTreatmentRows query graph := by
  classical
  rcases last_assignment_replacement query incoming downstream first internal with receiving |
    ⟨i, index, otherBucket, active⟩
  · exact receiving_source_conflict_retains_rows query choose treatmentOutside treatmentParent
      receiving first fromReceiver (.inl downstream)
  · by_cases differsFromFirst : query.hardSource index = query.hardSource source
    · exact different_terminal_buckets_retain_rows query choose connected treatmentOutside treatmentParent
        (fun same => otherBucket (same.trans oneBucket.symm)) active second
        (fun same => different (differsFromFirst.symm.trans same))
    · exact different_terminal_buckets_retain_rows query choose connected treatmentOutside treatmentParent
        otherBucket active first differsFromFirst

#print axioms selected_internal_route_has_first_edge
#print axioms last_assignment_replacement
#print axioms downstream_internal_route_retains_rows

end CtfLean.PAGParallelActiveRoutes
