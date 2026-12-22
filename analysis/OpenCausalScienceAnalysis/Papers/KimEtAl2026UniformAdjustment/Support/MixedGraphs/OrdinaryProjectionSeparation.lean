import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.LatentSegmentCompression

/-!
# Separation in the ordinary latent projection

The reverse direction expands a marked projected edge to either a directed
hidden path or the two directed arms of a simple hidden fork. All inserted
interior vertices are hidden noncolliders and therefore unconditioned.
The projected and full DAGs agree on observed ancestry, so all observed
turns retain their activity.
-/

namespace CtfLean.OrdinaryProjectionSeparation

open BowDownward WorldTerms HiddenElimination ObservedProjection MSeparation MActiveWalks
  HiddenColliderDetours LatentSegmentCompression

variable {Node : Type} {graph : Graph Node} {visible condition : Node → Prop}

private theorem start_visible_implies_finish {x y : Node}
    (route : HiddenRoute graph visible x y) (seen : visible x) : x = y := by
  cases route with
  | here => rfl
  | prepend _ hidden _ => exact (hidden seen).elim

private theorem forward_mark {p x : Node} (parent : graph.parent p x) :
    markedEdge (dagDiagram graph) p false x true :=
  .inl ⟨rfl, rfl, parent⟩

private theorem active_noncollider {x : Node} {incoming outgoing : Bool}
    (unconditioned : ¬ condition x) (noncollider : ¬ (incoming = true ∧ outgoing = true)) :
    ActiveAt (dagDiagram graph) condition x incoming outgoing :=
  ⟨fun impossible => (noncollider impossible).elim, fun _ => unconditioned⟩

private theorem expand_hidden_route (supported : ∀ x, condition x → visible x)
    {x y : Node} (different : x ≠ y) (route : HiddenRoute graph visible x y) :
    ∃ inside, MixedWalk (dagDiagram graph) (ActiveAt (dagDiagram graph) condition)
      x false y true inside := by
  induction route with
  | here => exact (different rfl).elim
  | @prepend x next y first _ rest ih =>
    by_cases finishes : next = y
    · subst next
      exact ⟨[], .edge (forward_mark first)⟩
    · obtain ⟨inside, later⟩ := ih finishes
      have unconditioned : ¬ condition next := fun inCondition =>
        finishes (start_visible_implies_finish rest (supported next inCondition))
      exact ⟨_, .prepend (forward_mark first)
        (active_noncollider unconditioned (fun marks => Bool.noConfusion marks.2)) later⟩

private theorem expand_through_hidden (supported : ∀ x, condition x → visible x)
    {x y : Node} (through : ThroughHidden graph visible x y) :
    ∃ inside, MixedWalk (dagDiagram graph) (ActiveAt (dagDiagram graph) condition) x false y true inside := by
  obtain ⟨first, hiddenSuffix, step⟩ := through
  by_cases finishes : first = y
  · subst first
    exact ⟨[], .edge (forward_mark step)⟩
  · obtain ⟨rest, expanded⟩ := expand_hidden_route supported finishes hiddenSuffix
    have unconditioned : ¬ condition first := fun inCondition =>
      finishes (start_visible_implies_finish hiddenSuffix (supported first inCondition))
    exact ⟨_, .prepend (forward_mark step)
      (active_noncollider unconditioned (fun marks => Bool.noConfusion marks.2)) expanded⟩

section Promoted

universe v s
variable {Full Root : Type} {Value : Full → Type v} {RootValue : Root → Type s}
variable {fullGraph : Graph Full} {visible : Full → Prop}

private theorem promote_route (scm : RootSCM Value RootValue fullGraph)
    {start finish : Full} (route : HiddenRoute fullGraph visible start finish) :
    HiddenRoute (promotedGraph scm) (promotedVisible visible) (.inl start) (.inl finish) := by
  induction route with
  | here => exact .here _
  | @prepend p x finish edge hidden _ ih =>
    exact .prepend (x := .inl x)
      (show (promotedGraph scm).parent (.inl p) (.inl x) from edge) hidden ih

private theorem promoted_directed_edge (scm : RootSCM Value RootValue fullGraph)
    {x y : Observed visible} (advance : ObservedParent fullGraph visible x y) :
    ThroughHidden (promotedGraph scm) (promotedVisible visible) (.inl x.val) (.inl y.val) := by
  obtain ⟨middle, route, step⟩ := advance
  exact ⟨.inl middle, promote_route scm route, step⟩

private theorem activeFull_of_activeObserved (scm : RootSCM Value RootValue fullGraph)
    (given : Observed visible → Prop) (x : Observed visible) (i o : Bool)
    (turn : ActiveAt (ordinaryProjection scm visible) given x i o) :
    ActiveAt (dagDiagram (promotedGraph scm)) (promotedCondition visible given) (.inl x.val) i o := by
  constructor
  · intro heads
    obtain ⟨conditioned, contains, ancestral⟩ := turn.1 heads
    exact ⟨.inl conditioned.val, ⟨conditioned.property, contains⟩,
      (observed_ancestry_iff_promoted scm visible x conditioned).mp ancestral⟩
  · intro noncollider includes
    exact turn.2 noncollider includes.choose_spec

private theorem expand_fork (scm : RootSCM Value RootValue fullGraph)
    (given : Observed visible → Prop) {x y : Observed visible}
    (witness : SimpleHiddenFork scm visible x y) :
    ∃ inside, MixedWalk (dagDiagram (promotedGraph scm))
      (ActiveAt (dagDiagram (promotedGraph scm)) (promotedCondition visible given))
        (.inl x.val) true (.inl y.val) true inside := by
  obtain ⟨different, common, _, _, hidden, left, right, _⟩ := witness
  have leftDifferent : common ≠ .inl x.val := fun same => hidden (same.symm ▸ x.property)
  have rightDifferent : common ≠ .inl y.val := fun same => hidden (same.symm ▸ y.property)
  obtain ⟨first, firstArm⟩ := expand_hidden_route (promotedCondition_observed given) leftDifferent left.route
  obtain ⟨last, lastArm⟩ := expand_hidden_route (promotedCondition_observed given) rightDifferent right.route
  have unconditioned : ¬ promotedCondition visible given common := fun supplied =>
    hidden (promotedCondition_observed given common supplied)
  have forkTurn : ActiveAt (dagDiagram (promotedGraph scm)) (promotedCondition visible given) common false false :=
    active_noncollider unconditioned (fun marks => Bool.noConfusion marks.1)
  exact ⟨_, firstArm.reverse_active.join forkTurn lastArm⟩

private theorem expand_projected_mark (scm : RootSCM Value RootValue fullGraph)
    (given : Observed visible → Prop) {x y : Observed visible} {a b : Bool}
    (mark : markedEdge (ordinaryProjection scm visible) x a y b) :
    ∃ inside, MixedWalk (dagDiagram (promotedGraph scm))
      (ActiveAt (dagDiagram (promotedGraph scm)) (promotedCondition visible given))
        (.inl x.val) a (.inl y.val) b inside := by
  rcases mark with ⟨rfl, rfl, direct⟩ | ⟨rfl, rfl, backwards⟩ | ⟨rfl, rfl, fork | swapped⟩
  · exact expand_through_hidden (promotedCondition_observed given) (promoted_directed_edge scm direct)
  · obtain ⟨inside, going⟩ := expand_through_hidden (promotedCondition_observed given)
      (promoted_directed_edge scm backwards)
    exact ⟨inside.reverse, going.reverse_active⟩
  · exact expand_fork scm given fork
  · obtain ⟨inside, going⟩ := expand_fork scm given swapped
    exact ⟨inside.reverse, going.reverse_active⟩

/-- A projected active walk has a full DAG active walk with the same
observed endpoint marks. Each turn at an observed vertex keeps its
activity under the same observed conditioning set. -/
theorem expand_projected_walk (scm : RootSCM Value RootValue fullGraph)
    (given : Observed visible → Prop) {x y : Observed visible} {a b : Bool}
    {inside : List (Observed visible)}
    (walk : MixedWalk (ordinaryProjection scm visible)
      (ActiveAt (ordinaryProjection scm visible) given) x a y b inside) :
    ∃ expanded, MixedWalk (dagDiagram (promotedGraph scm))
      (ActiveAt (dagDiagram (promotedGraph scm)) (promotedCondition visible given))
        (.inl x.val) a (.inl y.val) b expanded := by
  induction walk with
  | edge mark => exact expand_projected_mark scm given mark
  | @prepend x next last a i o b inside mark turn tail ih =>
    obtain ⟨first, expandedEdge⟩ := expand_projected_mark scm given mark
    obtain ⟨rest, expandedTail⟩ := ih
    exact ⟨_, expandedEdge.join (activeFull_of_activeObserved scm given next i o turn) expandedTail⟩

theorem ordinary_mconnection_lifts (scm : RootSCM Value RootValue fullGraph)
    (given : Observed visible → Prop) (x y : Observed visible)
    (connected : MConnected (ordinaryProjection scm visible) given x y) :
    MConnected (dagDiagram (promotedGraph scm)) (promotedCondition visible given)
      (.inl x.val) (.inl y.val) := by
  obtain ⟨a, b, _, path, simple⟩ := connected
  have different : (Sum.inl x.val : Sum Full Root) ≠ .inl y.val := by
    intro eq
    have equals : x = y := Subtype.ext (Sum.inl.inj eq)
    exact (List.nodup_cons.mp simple).1 (List.mem_append_right _ (List.mem_singleton.mpr equals))
  obtain ⟨inside, expanded⟩ := expand_projected_walk scm given path
  exact (active_walk_iff_mconnected (dagDiagram (promotedGraph scm)) (promotedCondition visible given)
    (.inl x.val) (.inl y.val) different).mp ⟨a, b, inside, expanded⟩

/-- Preserve every observed m-connection under ordinary latent projection
of an arbitrary rooted full DAG, under every observed conditioning set. -/
theorem ordinary_mconnection_iff (scm : RootSCM Value RootValue fullGraph)
    (given : Observed visible → Prop) (x y : Observed visible) :
    MConnected (ordinaryProjection scm visible) given x y ↔
      MConnected (dagDiagram (promotedGraph scm)) (promotedCondition visible given)
        (.inl x.val) (.inl y.val) :=
  ⟨ordinary_mconnection_lifts scm given x y, full_mconnection_projects scm given x y⟩

theorem ordinary_mseparation_iff (scm : RootSCM Value RootValue fullGraph)
    (given : Observed visible → Prop) (x y : Observed visible) :
    MSeparated (ordinaryProjection scm visible) given x y ↔
      MSeparated (dagDiagram (promotedGraph scm)) (promotedCondition visible given)
        (.inl x.val) (.inl y.val) :=
  not_congr (ordinary_mconnection_iff scm given x y)

end Promoted

#print axioms expand_projected_walk
#print axioms ordinary_mconnection_iff
#print axioms ordinary_mseparation_iff

end CtfLean.OrdinaryProjectionSeparation
