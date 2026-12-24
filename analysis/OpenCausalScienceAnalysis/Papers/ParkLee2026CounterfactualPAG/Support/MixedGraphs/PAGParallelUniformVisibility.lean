import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPcBucketTransfer
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvariantParentFollowing

/-! A visible treatment input is visible at every member of the same
target bucket. The original visibility witness retargets in one
standard MAG and yields a class-invariant witness. -/

namespace CtfLean.PAGParallelUniformVisibility

open BowDownward LatentProjection MaximalProjectionCompletion MSeparation LEGMarkSelection LEGMarkEquivalence
open LoyalMAGCompletion LoyalHeadSaturatedPaths InvariantMarkBalance InvariantDiscriminatingPrefix
open PAGRootedCompletion PAGVisibleColliderTransfer PAGStandardAugmentation
open PAGParallelActiveRoutes PAGParallelPcBucketTransfer SelectedBucketInvisibleArrow

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}

private theorem adj_reverse {g : Diagram V} {p x : V} (edge : GraphAdj g p x) : GraphAdj g x p := by
  rcases edge with arrow | back | spouses
  · exact .inr (.inl arrow)
  · exact .inl back
  · exact .inr (.inr (spouses.elim Or.inr Or.inl))

private theorem incoming_head_excludes_ancestry {g : Diagram V} (mag : BaseMAG g)
    {d p : V} (intoP : HeadInto g d p) (fromP : Ancestor g.directed p d) : False := by
  rcases intoP with arrow | spouses
  · exact mag.acyclic _ _ arrow fromP
  · exact (mag.ancestral _ _ spouses).2 fromP

private theorem pair_has_invariant_heads {circles : Diagram V} {p x : V}
    (pair : Spouses (completeWith reference circles) p x) :
    GraphAdj reference p x ∧ InvariantHead reference p x ∧ InvariantHead reference x p := by
  rcases pair with direct | reverse
  · exact direct
  · exact ⟨adj_reverse reverse.1, reverse.2.2, reverse.2.1⟩

private theorem invariant_outside_parent (refMAG : BaseMAG reference) (membership : BucketMarks reference bucket)
    {p x : V} (tail : InvariantTail reference p x) :
    possibleParent reference p x ∧ bucket p ≠ bucket x := by
  have identity : MarkovEquivalent reference reference := fun _ _ _ _ _ _ => Iff.rfl
  have edge := tail reference refMAG identity
  have adj : GraphAdj reference p x := .inl edge
  have intoX : InvariantHead reference p x := fun candidate valid eq => .inl (tail candidate valid eq)
  refine ⟨⟨adj, fun reverse => incoming_head_excludes_ancestry refMAG (reverse reference refMAG identity)
    (.tail (.refl _) edge)⟩, fun same => ((membership p x adj).mp same).1 intoX⟩

private theorem directed_outside_possible (membership : BucketMarks reference bucket)
    {circles : Diagram V} {p x : V} (outside : bucket p ≠ bucket x)
    (edge : possibleParent reference p x) : (completeWith reference circles).directed p x := by
  have head : InvariantHead reference p x := by
    apply Classical.byContradiction
    intro none
    exact outside ((membership p x edge.1).mpr ⟨none, edge.2⟩)
  exact ⟨edge.1, .inl ⟨head, edge.2⟩⟩

private theorem invariant_path_head_and_parents {firstTarget d a : V} {middle : List V}
    (path : InvariantParentColliderPrefix reference firstTarget d middle a) :
    InvariantHead reference d (middle.headD a) ∧ ∀ p ∈ middle, InvariantTail reference p firstTarget := by
  induction path with
  | edge edge => exact ⟨edge, fun _ member => (List.not_mem_nil member).elim⟩
  | prepend intoFirst parent _ _ ih =>
    refine ⟨intoFirst, fun p member => ?_⟩
    rcases List.mem_cons.mp member with rfl | later
    · exact parent
    · exact ih.2 p later

private theorem collider_walk_with_retargeted_parents {g : Diagram V} {oldTarget newTarget d a : V}
    {first last : Bool} {middle : List V}
    (walk : MixedWalk g (ParentCollider g oldTarget) d first a last middle)
    (parents : ∀ p ∈ middle, g.directed p newTarget) :
    ColliderWalk g (fun p => g.directed p newTarget) d first a last middle := by
  induction walk with
  | edge edge => exact .single edge
  | prepend edge turns _ ih =>
    obtain ⟨rfl, rfl, _⟩ := turns
    exact .prepend edge (parents _ List.mem_cons_self)
      (ih (fun p member => parents p (List.mem_cons_of_mem _ member)))

private theorem simple_walk_is_path {g : Diagram V} {inside : V → Prop} {d a : V}
    {first last : Bool} {middle : List V}
    (walk : ColliderWalk g inside d first a last middle) (simple : (d :: (middle ++ [a])).Nodup) :
    ColliderPath g inside d first a last middle := by
  induction walk with
  | single edge =>
    exact .single (fun same => (List.nodup_cons.mp simple).1 (List.mem_singleton.mpr same)) edge
  | prepend edge kept _ ih =>
    obtain ⟨outside, rest⟩ := List.nodup_cons.mp simple
    exact .prepend (fun same => outside (List.mem_cons.mpr (.inl same)))
      (fun same => outside (by simp [same]))
      (fun present => outside (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl present)))))
      edge kept (ih rest)

private theorem prefix_changes_base {other : Diagram V} (eqv : MarkovEquivalent other reference)
    {target d source : V} {middle : List V} (path : InvariantParentColliderPrefix other target d middle source) :
    InvariantParentColliderPrefix reference target d middle source := by
  induction path with
  | edge into =>
    exact .edge (fun candidate valid eq => into candidate valid (MarkovEquivalent.trans eqv eq))
  | prepend into parent reverse _ ih =>
    exact .prepend (fun candidate valid eq => into candidate valid (MarkovEquivalent.trans eqv eq))
      (fun candidate valid eq => parent candidate valid (MarkovEquivalent.trans eqv eq))
      (fun candidate valid eq => reverse candidate valid (MarkovEquivalent.trans eqv eq)) ih

set_option maxHeartbeats 1200000 in
theorem visibility_transfers_to_same_bucket
    (refMAG : BaseMAG reference) (membership : BucketMarks reference bucket)
    (incoming : UniformIncoming bucket (possibleParent reference))
    (spouses : UniformOutsideSpouses bucket (headSaturated reference))
    {circles : Diagram V}
    (valid : BaseMAG (completeWith reference circles)) (equiv : MarkovEquivalent reference (completeWith reference circles))
    {a x y : V} (same : bucket x = bucket y) (visible : InvariantVisibility reference a x) :
    InvariantVisibility reference a y := by
  classical
  let completed := completeWith reference circles
  obtain ⟨aParent, d, middle, simple, noAdjX, route⟩ := visible
  have newParent (p : V) (invariant : InvariantTail reference p x) :
      possibleParent reference p x ∧ bucket p ≠ bucket x ∧ completed.directed p y := by
    obtain ⟨possible, outside⟩ := invariant_outside_parent refMAG membership invariant
    exact ⟨possible, outside, directed_outside_possible membership
      (fun joined => outside (joined.trans same.symm)) (incoming p x y outside same possible)⟩
  let first := middle.headD a
  obtain ⟨originalHead, oldParents⟩ := invariant_path_head_and_parents route
  have firstParent : InvariantTail reference first x := by
    cases middle with
    | nil => exact aParent
    | cons p rest => exact oldParents p List.mem_cons_self
  have atFirst := newParent first firstParent
  have headActual := originalHead completed valid equiv
  have dOutside : bucket d ≠ bucket y := by
    intro joined
    have firstToD := incoming first x d atFirst.2.1 (same.trans joined.symm) atFirst.1
    have firstOutsideD : bucket first ≠ bucket d := fun equal => atFirst.2.1 (equal.trans (joined.trans same.symm))
    have edge : completed.directed first d := directed_outside_possible membership firstOutsideD firstToD
    exact incoming_head_excludes_ancestry valid headActual (.tail (.refl _) edge)
  have noAdjY : ¬ GraphAdj reference d y := by
    intro adjacency
    by_cases intoY : InvariantHead reference y d
    · by_cases intoD : InvariantHead reference d y
      · have was : Spouses (headSaturated reference) d y := .inl ⟨adjacency, intoD, intoY⟩
        have alsoX := spouses d y x dOutside same.symm was
        exact noAdjX (alsoX.elim And.left (fun reverse => adj_reverse reverse.1))
      · have direction : completed.directed y d :=
          directed_outside_possible membership (Ne.symm dOutside) ⟨adj_reverse adjacency, intoD⟩
        exact incoming_head_excludes_ancestry valid headActual (.tail (.tail (.refl _) atFirst.2.2) direction)
    · exact noAdjX ((incoming d y x dOutside same.symm ⟨adjacency, intoY⟩).1)
  have different : d ≠ y := fun equal => dOutside (congrArg bucket equal)
  have sameSkeleton := equivalent_same_skeleton refMAG valid equiv
  have oldSimple : (d :: (middle ++ [a])).Nodup := by
    have before : (d :: (middle ++ [a])).Sublist (d :: (middle ++ [a, x])) := by
      simp
    exact simple.sublist before
  obtain ⟨mark, actualPath, _⟩ := route.mixed_parent_route completed valid equiv
  have retargeted := simple_walk_is_path (collider_walk_with_retargeted_parents actualPath
    (fun p member => (newParent p (oldParents p member)).2.2)) oldSimple
  have invariantFirst : InvariantHead completed d (middle.headD a) :=
    fun candidate valid eq => originalHead candidate valid (MarkovEquivalent.trans equiv eq)
  have completedSpouses (p q : V) (pair : Spouses completed p q) :
      InvariantHead completed p q ∧ InvariantHead completed q p := by
    obtain ⟨_, one, other⟩ := pair_has_invariant_heads pair
    exact ⟨fun c m e => one c m (MarkovEquivalent.trans equiv e),
      fun c m e => other c m (MarkovEquivalent.trans equiv e)⟩
  obtain ⟨parent, witness, middle', simple', absent', route'⟩ :=
    invariant_visibility_of_first_invariant_head valid completedSpouses (newParent a aParent).2.2 different
      (fun edge => noAdjY ((sameSkeleton d y).mpr edge)) retargeted invariantFirst
  have back := MarkovEquivalent.symm equiv
  exact ⟨fun c m e => parent c m (MarkovEquivalent.trans back e), witness, middle', simple',
    fun adjacency => absent' ((sameSkeleton witness y).mp adjacency), prefix_changes_base back route'⟩

theorem uniform_visibility_of_standard_completion
    (refMAG : BaseMAG reference) (membership : BucketMarks reference bucket)
    (incoming : UniformIncoming bucket (possibleParent reference))
    (spouses : UniformOutsideSpouses bucket (headSaturated reference))
    {circles : Diagram V}
    (valid : BaseMAG (completeWith reference circles)) (equiv : MarkovEquivalent reference (completeWith reference circles)) :
    UniformIncomingVisibility reference bucket := by
  intro p x y _ same _
  exact ⟨visibility_transfers_to_same_bucket refMAG membership incoming spouses valid equiv same,
    visibility_transfers_to_same_bucket refMAG membership incoming spouses valid equiv same.symm⟩

#print axioms visibility_transfers_to_same_bucket
#print axioms uniform_visibility_of_standard_completion

end CtfLean.PAGParallelUniformVisibility
