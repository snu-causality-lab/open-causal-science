import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGStalledSelectedOuterChildren
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGStalledTrimmedDistricts
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryTrimmedHedge
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryBoundaryInputs
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelUniformVisibility

/-! The precise stalled recursive frame of an ordinary IDP call
produces the original parallel-event counterpair on one standard
compatible diagram. -/

namespace CtfLean.PAGStalledIDPParallelCounterpair

open BowDownward LatentProjection MaximalProjectionCompletion MSeparation
open LEGMarkSelection MAGMarkExtension LEGResponseRepresentation LoyalMAGCompletion LoyalHeadSaturatedPaths
open AridInducingPaths FiniteExogenous WorldTerms IntrinsicSinks IntrinsicKernelPath
open PAGCoverMembers PAGRootedCompletion PAGStandardAugmentation PAGInducingVisibility
open PAGParallelPrefixPc PAGParallelUniformVisibility PAGParallelPcBucketTransfer PAGParallelBucketPcPaths
open PAGParallelAncestry PAGParallelActiveRoutes PAGBucketReachability PAGBucketElimination
open PAGOrdinaryBoundaryInputs PAGOrdinaryBoundaryRemoval PAGStalledIDPSourceChoice
open PAGStalledSelectedInnerPaths PAGStalledSelectedOuterChildren PAGStalledTrimmedDistricts
open PAGOrdinaryTrimmedHedge PAGKnownDiagramWorlds SelectedBucketInvisibleArrow

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}

private theorem standard_MAG_view_is_compatible {mag : Diagram V} (valid : BaseMAG mag)
    {graph : WorldTerms.Graph V} (directed : graph.parent = mag.directed) :
    CompatibleWith mag ⟨graph.parent, Spouses mag⟩ := by
  have identity : ProjectsTo mag mag :=
    ⟨fun p x => (dagProjectedAdj_iff mag p x).symm.trans (base_dag_adj_iff valid p x),
      fun p x => (dagProjectedDirected_iff mag p x).symm.trans (base_dag_directed_iff valid p x),
      fun p x => (dagProjectedBidirected_iff mag p x).symm.trans (base_dag_bidirected_iff valid p x)⟩
  rw [directed]
  exact symmetricDiagram_compatible (fun p x arrow => valid.acyclic p x arrow)
    (fun x pair => (valid.ancestral x x pair).1 (.refl x)) identity

private theorem mag_spouse_walk_to_typed {mag : Diagram V} {graph : WorldTerms.Graph V}
    {S : V → Prop} {x y : V} (route : Ancestor (WithinSpouse mag S) x y) :
    Walk (biEdge (ambient graph (Spouses mag)) S) x y := by
  induction route with
  | refl => exact .refl _
  | tail _ edge ih => exact .tail ih ⟨edge.1,edge.2.1,.inl edge.2.2⟩

set_option maxHeartbeats 3000000 in
/-- The original query supplies the exact treatment-deleted target.
A stalled frame for the ordinary call has the upper target boundary
from Jaber et al. (2019), supplementary Lemma 4. -/
theorem exact_ordinary_stalled_frame_gives_parallel_counterpair
    [DecidableEq V] [Fintype V] {Name : V → Type} [∀ v, Fintype (Name v)] {k : Nat}
    (query : ParallelQuery Name k)
    (refValid : BaseMAG reference) (finite : Enumerated V)
    (membership : BucketMarks reference bucket)
    (simplicial : TwoSimplicialVertices bucket (possibleParent reference))
    (incoming : UniformIncoming bucket (possibleParent reference))
    (spouses : UniformOutsideSpouses bucket (headSaturated reference))
    (uniform : UniformPcHead reference bucket)
    (rank : Bucket → Nat)
    (ptOrder : ∀ p x, possibleParent reference p x →
      bucket p ≠ bucket x → rank (bucket p) < rank (bucket x))
    {initial current subTarget : Finset V} (frame : StalledFrame reference bucket current subTarget)
    (exactInitial : ∀ x, x ∈ initial ↔ ReachWithin (possibleParent reference) (· ≠ query.treatment) x query.outcome)
    (initialBoundary : WholeVisibleBoundary reference bucket (· ∈ initial))
    (narrowed : subTarget ⊆ initial)
    (subTargetBoundary : NoInvisibleIncoming reference initial subTarget) :
    ∃ (graph : WorldTerms.Graph V) (bidirected : V → V → Prop), DiagramInClass reference graph bidirected ∧
      OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) query.plan [query.atom] := by
  classical
  obtain ⟨root,rootIn,latest,selected,choices,graph,standard,orientation⟩ :=
    stalled_frame_has_Lemma2_standard_orientation frame refValid finite membership uniform simplicial incoming rank ptOrder
  obtain ⟨circles,valid,equiv,parents⟩ := standard
  let mag := completeWith reference circles
  have sameParents : graph.parent = mag.directed :=
    funext fun p => funext fun x => propext (parents p x)
  have orientationMAG : BucketOrientation bucket (possibleParent reference) mag.directed selected := by
    rw [← sameParents]
    exact orientation
  have compatible : CompatibleWith mag ⟨graph.parent, Spouses mag⟩ :=
    standard_MAG_view_is_compatible valid sameParents
  have member : DiagramInClass reference graph (Spouses mag) :=
    ⟨mag, valid, MarkovEquivalent.symm equiv, compatible⟩
  have visible := uniform_visibility_of_standard_completion refValid membership incoming spouses valid equiv
  let S : V → Prop := fun x => selected x ∧ x ∈ current
  let C : V → Prop := fun x => selected x ∧ x ∈ subTarget
  have below (x : V) (inX : C x) : S x := ⟨inX.1, frame.strict.subset inX.2⟩
  have localLinks (x : V) (inX : C x) : PAGStalledHedgeLinks.LinksToDistrict mag C x root := by
    by_cases equal : x = root
    · subst x
      exact .inl (.refl _)
    obtain ⟨_, route⟩ := selected_inner_sources_keep_pc_paths_in_same_standard_MAG
      frame choices refValid membership uniform spouses rank ptOrder latest valid equiv orientationMAG
      x inX.1 inX.2 equal
    exact headed_pc_path_links_back_to_start route rfl ⟨choices.rootIsLatestSource,rootIn⟩ inX
  have children (x : V) (inX : S x) (out : ¬ C x) : HasLinkedChild mag S x :=
    every_outer_source_has_invisible_or_district_child choices refValid membership spouses visible incoming uniform
      valid equiv orientationMAG x inX.1 (fun h => out ⟨inX.1,h⟩)
  have someIntervention : ∃ x, S x ∧ x ∉ initial := by
    obtain ⟨x, use, outside⟩ := stalled_frame_sources_include_original_intervention
      frame choices initialBoundary.wholeBucket subTargetBoundary rank ptOrder
    exact ⟨x, ⟨use,choices.active x use⟩, outside⟩
  have noInvisible (x y : V) (_ : S x) (_ : S y) (outside : x ∉ initial) (inside : ¬ y ∉ initial) :
      ¬ InvisibleMAGBow.InvisibleDirectedEdge mag x y := by
    intro unseen
    have originalPossible := standard_parent_is_possible (graph := graph)
      (show StandardDirectedPart reference graph from ⟨circles,valid,equiv,parents⟩)
      ((parents x y).mpr unseen.1)
    exact MAG_invisible_excludes_original_visibility refValid valid equiv unseen
      (initialBoundary.visibleIncoming x y outside (Classical.byContradiction inside) originalPossible)
  obtain ⟨_, contained, innerSpouses, outerIntervenes, outwardChild⟩ :=
    linked_sources_yield_trimmed_districts valid finite
      (show C root from ⟨choices.rootIsLatestSource,rootIn⟩) below localLinks children someIntervention noInvisible
  refine ⟨graph,Spouses mag,member, ?_⟩
  exact trimmed_ordinary_failure_gives_original_parallel_counterpair query orientation
    (fun _ _ => standard_parent_is_possible (show StandardDirectedPart reference graph from ⟨circles,valid,equiv,parents⟩))
    member exactInitial (fun _ keep => keep.1.1) (fun _ keep => narrowed keep.1.2)
    outerIntervenes contained (fun _ _ left right => mag_spouse_walk_to_typed (innerSpouses _ _ left right))
    (fun x hx notInner => by
      obtain ⟨child, stays, arrow, connected⟩ := outwardChild x hx notInner
      exact ⟨child, stays, (parents x child).mpr arrow, mag_spouse_walk_to_typed connected⟩)

#print axioms exact_ordinary_stalled_frame_gives_parallel_counterpair

end CtfLean.PAGStalledIDPParallelCounterpair
