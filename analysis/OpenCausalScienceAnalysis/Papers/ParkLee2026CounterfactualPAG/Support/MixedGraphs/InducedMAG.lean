import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ProjectionMSeparation

/-!
# The induced no-selection MAG of a full DAG

The directed and bidirected marks are formed from projected inducing
adjacencies and ancestry. They make a maximal ancestral graph, and both
ancestry and observed m-separation agree exactly with the originating DAG.
Any other MAG with those properties has the same marked edges.
-/

namespace CtfLean.InducedMAG

open BowDownward LatentProjection MaximalProjectionCompletion MAGMarkExtension
  MSeparation ProjectionMConnection ProjectionMSeparation

variable {V : Type} {g n : Diagram V}

private theorem collider_path_swap_ancestry {s t x y : V} {a b : Bool} {inside : List V}
    (path : ColliderPath g (EndpointAncestor g s t) x a y b inside) :
    ColliderWalk g (EndpointAncestor g t s) x a y b inside := by
  induction path with
  | single _ mark => exact .single mark
  | prepend _ _ _ mark allows _ ih => exact .prepend mark (allows.elim Or.inr Or.inl) ih

private theorem induced_path_endpoints_distinct {x y : V} {a b : Bool} {inside : List V}
    (path : ColliderPath g (EndpointAncestor g x y) x a y b inside) : x ≠ y := by
  cases path with
  | single distinct _ => exact distinct
  | prepend _ distinct _ _ _ _ => exact distinct

theorem projected_adjacency_symmetric {x y : V} (adjacent : projectedAdj g x y) :
    projectedAdj g y x := by
  obtain ⟨a, b, inside, path⟩ := adjacent
  have walk := (collider_path_swap_ancestry path).reverse
  obtain ⟨a', b', remaining, simple, _, _⟩ :=
    simplify_collider_walk walk (Ne.symm (induced_path_endpoints_distinct path))
  exact ⟨a', b', remaining, simple⟩

private theorem projected_bidirected_symmetric {x y : V} (pair : projectedBidirected g x y) :
    projectedBidirected g y x :=
  ⟨projected_adjacency_symmetric pair.1, pair.2.2, pair.2.1⟩

def maximalProjection (g : Diagram V) : Diagram V :=
  ⟨projectedDirected g, projectedBidirected g⟩

theorem projectsTo_maximal_projection (g : Diagram V) : ProjectsTo g (maximalProjection g) := by
  refine ⟨?_, fun _ _ => Iff.rfl, ?_⟩
  · intro s t
    constructor
    · intro adjacent
      by_cases forward : Ancestor g.directed s t
      · exact Or.inl ⟨adjacent, forward⟩
      · by_cases backward : Ancestor g.directed t s
        · exact Or.inr (Or.inl ⟨projected_adjacency_symmetric adjacent, backward⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨adjacent, forward, backward⟩))
    · rintro (forward | backward | first | reverse)
      · exact forward.1
      · exact projected_adjacency_symmetric backward.1
      · exact first.1
      · exact projected_adjacency_symmetric reverse.1
  · intro s t
    exact ⟨Or.inl, fun spouse => spouse.elim id projected_bidirected_symmetric⟩

/-- The graph given by the projection's marked edges is genuinely maximal
and ancestral. For maximality use exact separation preservation at its own
ancestral conditioning set, with matched ancestry in the old graph. -/
theorem projected_graph_is_MAG (acyclic : Acyclic g) (projection : ProjectsTo g n) : BaseMAG n := by
  have ancestry := projection_ancestry_iff acyclic projection
  constructor
  · intro x y directed backwards
    obtain ⟨⟨_, _, _, path⟩, forward⟩ := (projection.directed x y).mpr directed
    have oldBack := (ancestry y x).mpr backwards
    have distinct := induced_path_endpoints_distinct path
    cases forward with
    | refl => exact distinct rfl
    | tail prior last => exact acyclic last (ancestor_trans oldBack prior)
  · intro x y spouses
    have old := (projection.bidirected x y).mpr spouses
    exact ⟨fun forward => old.2.1 ((ancestry x y).mpr forward),
      fun backward => old.2.2 ((ancestry y x).mpr backward)⟩
  · intro x y inducing
    have active := (active_at_ancestor_separator_iff n x y).mpr inducing
    have oldActive := mconnected_from_projection acyclic projection active
    have sameCondition : AncestorSeparator n x y = AncestorSeparator g x y := by
      funext v
      apply propext
      exact and_congr (or_congr (ancestry v x).symm (ancestry v y).symm) Iff.rfl
    rw [sameCondition] at oldActive
    exact (projection.adjacency x y).mp ((active_at_ancestor_separator_iff g x y).mp oldActive)

theorem maximalProjection_is_MAG (acyclic : Acyclic g) : BaseMAG (maximalProjection g) :=
  projected_graph_is_MAG acyclic (projectsTo_maximal_projection g)

private theorem old_adjacency_is_always_active (mag : BaseMAG g) {s t : V}
    (adjacent : GraphAdj g s t) (condition : V → Prop) : MConnected g condition s t := by
  have adjPath : projectedAdj g s t :=
    (dagProjectedAdj_iff g s t).mp ((base_dag_adj_iff mag s t).mpr adjacent)
  obtain ⟨_, _, _, path⟩ := adjPath
  have distinct := induced_path_endpoints_distinct path
  rcases adjacent with direct | reverse | spouses
  · exact ⟨false, true, [], .edge (.inl ⟨rfl, rfl, direct⟩), by simp [distinct]⟩
  · exact ⟨true, false, [], .edge (.inr (.inl ⟨rfl, rfl, reverse⟩)), by simp [distinct]⟩
  · exact ⟨true, true, [], .edge (.inr (.inr ⟨rfl, rfl, spouses⟩)), by simp [distinct]⟩

private theorem adjacency_from_equivalent_MAG (oldMAG : BaseMAG g) (newMAG : BaseMAG n)
    (equivalent : MarkovEquivalent g n) {s t : V} (old : GraphAdj g s t) : GraphAdj n s t := by
  apply Classical.byContradiction
  intro nonedge
  have oldPath := old_adjacency_is_always_active oldMAG old (AncestorSeparator n s t)
  have distinct : s ≠ t := by
    obtain ⟨_, _, _, _, simple⟩ := oldPath
    exact fun equal => (List.nodup_cons.mp simple).1
      (List.mem_append_right _ (List.mem_singleton.mpr equal))
  have newPath := (equivalent s t (AncestorSeparator n s t) distinct
    (fun self => self.2.1 rfl) (fun self => self.2.2 rfl)).mp oldPath
  exact baseMAG_ancestor_separator newMAG nonedge newPath

/-- For no-selection MAGs, the separation model determines the skeleton
and the directed ancestry determines all the endpoint marks. -/
theorem equivalent_MAG_with_same_ancestry (oldMAG : BaseMAG g) (newMAG : BaseMAG n)
    (equivalent : MarkovEquivalent g n)
    (ancestry : ∀ x y, Ancestor g.directed x y ↔ Ancestor n.directed x y) :
    (∀ x y, g.directed x y ↔ n.directed x y) ∧
    (∀ x y, Spouses g x y ↔ Spouses n x y) := by
  have skeleton (x y : V) : GraphAdj g x y ↔ GraphAdj n x y :=
    ⟨adjacency_from_equivalent_MAG oldMAG newMAG equivalent,
      adjacency_from_equivalent_MAG newMAG oldMAG
        (fun s t condition distinct noSource noTarget =>
          (equivalent s t condition distinct noSource noTarget).symm)⟩
  have directedAs (graph : Diagram V) (mag : BaseMAG graph) (s t : V) :
      graph.directed s t ↔ GraphAdj graph s t ∧ Ancestor graph.directed s t :=
    (base_dag_directed_iff mag s t).symm.trans
      (and_congr (base_dag_adj_iff mag s t) (observed_ancestor_iff graph s t))
  have spousesAs (graph : Diagram V) (mag : BaseMAG graph) (s t : V) :
      Spouses graph s t ↔ GraphAdj graph s t ∧
        ¬ Ancestor graph.directed s t ∧ ¬ Ancestor graph.directed t s :=
    (base_dag_bidirected_iff mag s t).symm.trans
      (and_congr (base_dag_adj_iff mag s t)
        (and_congr (not_congr (observed_ancestor_iff graph s t))
          (not_congr (observed_ancestor_iff graph t s))))
  exact ⟨fun s t => (directedAs g oldMAG s t).trans
      ((and_congr (skeleton s t) (ancestry s t)).trans (directedAs n newMAG s t).symm),
    fun s t => (spousesAs g oldMAG s t).trans
      ((and_congr (skeleton s t) (and_congr (not_congr (ancestry s t))
        (not_congr (ancestry t s)))).trans (spousesAs n newMAG s t).symm)⟩

section FullDAG

open WorldTerms HiddenElimination ObservedProjection HiddenColliderDetours LatentSegmentCompression

universe v r
variable {Full Root : Type} {Value : Full → Type v} {RootValue : Root → Type r}
variable {graph : Graph Full} {visible : Full → Prop}

def inducedMAG (scm : RootSCM Value RootValue graph) (visible : Full → Prop) :
    Diagram (Observed visible) :=
  maximalProjection (ordinaryProjection scm visible)

theorem inducedMAG_is_MAG (scm : RootSCM Value RootValue graph) :
    BaseMAG (inducedMAG scm visible) :=
  maximalProjection_is_MAG (ordinary_projection_acyclic scm)

theorem inducedMAG_matches_full_DAG_separation (scm : RootSCM Value RootValue graph)
    (condition : Observed visible → Prop) (s t : Observed visible) :
    MConnected (inducedMAG scm visible) condition s t ↔ MConnected (dagDiagram (promotedGraph scm))
      (promotedCondition visible condition) (.inl s.val) (.inl t.val) :=
  full_DAG_maximal_projection_mconnection_iff scm
    (projectsTo_maximal_projection (ordinaryProjection scm visible)) condition s t

theorem inducedMAG_matches_full_DAG_ancestry (scm : RootSCM Value RootValue graph)
    (s t : Observed visible) :
    Ancestor (inducedMAG scm visible).directed s t ↔
      Ancestor (promotedGraph scm).parent (.inl s.val) (.inl t.val) :=
  (projection_ancestry_iff (ordinary_projection_acyclic scm)
    (projectsTo_maximal_projection (ordinaryProjection scm visible)) s t).symm.trans
      (observed_ancestry_iff_promoted scm visible s t)

/-- Any supplied no-selection MAG representing the full DAG's observed
separation and directed ancestry has precisely the canonical induced marks. -/
theorem inducedMAG_unique (scm : RootSCM Value RootValue graph)
    {candidate : Diagram (Observed visible)} (maximal : BaseMAG candidate)
    (sep : ∀ (given : Observed visible → Prop) s t, MConnected candidate given s t ↔
      MConnected (dagDiagram (promotedGraph scm)) (promotedCondition visible given)
        (.inl s.val) (.inl t.val))
    (ancestry : ∀ s t, Ancestor candidate.directed s t ↔
      Ancestor (promotedGraph scm).parent (.inl s.val) (.inl t.val)) :
    (∀ s t, candidate.directed s t ↔ (inducedMAG scm visible).directed s t) ∧
    (∀ s t, Spouses candidate s t ↔ Spouses (inducedMAG scm visible) s t) := by
  apply equivalent_MAG_with_same_ancestry maximal (inducedMAG_is_MAG scm)
  · intro s t given _ _ _
    exact (sep given s t).trans (inducedMAG_matches_full_DAG_separation scm given s t).symm
  · intro s t
    exact (ancestry s t).trans (inducedMAG_matches_full_DAG_ancestry scm s t).symm

end FullDAG

#print axioms projectsTo_maximal_projection
#print axioms projected_graph_is_MAG
#print axioms equivalent_MAG_with_same_ancestry
#print axioms inducedMAG_matches_full_DAG_separation
#print axioms inducedMAG_unique

end CtfLean.InducedMAG
