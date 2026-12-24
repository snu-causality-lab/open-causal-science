import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryInvisibleCrossing
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGActualOrdinaryFailure
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGStalledIDPParallelCounterpair

/-! An ordinary whole-target failure trace yields an actual
same-compatible-diagram counterpair for that kernel. -/

namespace CtfLean.PAGOrdinaryFailureKernelCounterpair

open BowDownward LatentProjection MSeparation LEGMarkSelection LEGResponseRepresentation
open LoyalMAGCompletion LoyalHeadSaturatedPaths FiniteExogenous WorldTerms IntrinsicSinks IntrinsicKernelPath
open PAGRootedCompletion PAGVisibleColliderTransfer PAGStandardAugmentation PAGInducingVisibility
open PAGSemanticCircleBuckets PAGSemanticBucketOrder PAGActualBucketSimplicial
open PAGParallelUniformVisibility PAGParallelPcBucketTransfer PAGParallelBucketPcPaths PAGBucketReachability
open PAGOrdinaryBoundaryRemoval PAGOrdinaryIDPFailureTrace PAGOrdinaryRegionBoundary
open PAGStalledIDPSourceChoice PAGStalledSelectedInnerPaths PAGStalledSelectedOuterChildren PAGStalledTrimmedDistricts
open PAGOrdinaryTrimmedHedge PAGOrdinaryKernelHedgeCounterpair PAGOrdinaryInvisibleCrossing
open InvariantMarkBalance SaturatedArrowheadCompleteness P1FromOrientationSupport OrientationRuleSaturation

open private valid_standard_orientation_exists from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGSemanticCircleBuckets
open private standard_MAG_view_is_compatible mag_spouse_walk_to_typed from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGStalledIDPParallelCounterpair

variable {V : Type} [Fintype V] [DecidableEq V] {reference : Diagram V}
variable {Value : V → Type} [∀ v, Fintype (Value v)]

set_option maxHeartbeats 3500000 in
theorem actual_ordinary_IDP_failure_has_same_diagram_kernel_counterpair
    [DecidableEq (Quotient (circleSetoid reference))]
    (refValid : BaseMAG reference) (finite : Enumerated V)
    (target : Finset V) (whole : IsWhole (bucketOf reference) target) (row : Valuation Value)
    (fails : IdentifyFailureTrace reference (bucketOf reference) Finset.univ target) :
    ∃ (graph : WorldTerms.Graph V) (bidirected : V → V → Prop),
      DiagramInClass reference graph bidirected ∧ SameDiagramKernelCounterpair graph bidirected Value target row := by
  classical
  by_cases visible : ∀ x y, x ∉ target → y ∈ target → possibleParent reference x y →
      InvariantVisibility reference x y
  · have balance := invariant_head_balance_of_orientation_support refValid finite
      (exhausted_arrowhead_completeness_supplies_orientation_support refValid finite
        (finite_MAG_exhausted_arrowhead_complete refValid finite))
    have membership := semantic_buckets_have_exact_circle_adjacencies refValid balance
    have incoming := semantic_buckets_have_uniform_external_possible_parents refValid finite balance
    have spouses := semantic_buckets_have_uniform_external_spouses refValid finite balance
    have simplicial := actual_circle_buckets_have_two_simplicial_vertices refValid finite
    obtain ⟨_,seed,seedEquiv⟩ := valid_standard_orientation_exists refValid finite balance
    have retarget := uniform_pc_heads_of_bucket_invariances refValid membership incoming spouses
      (uniform_visibility_of_standard_completion refValid membership incoming spouses seed seedEquiv)
    obtain ⟨rank,order⟩ := actual_circle_buckets_have_topological_order reference refValid finite
    have regions := original_PAG_regions_have_no_invisible_incoming
      refValid finite membership simplicial incoming spouses retarget rank order
    obtain ⟨current,subTarget,stalled,narrowed,boundary⟩ :=
      failed_IDP_trace_yields_stalled_subtarget regions fails
        (initial := target) (fun _ => id) whole (fun _ valid outside _ _ => (outside valid).elim)
    obtain ⟨root,rootIn,latest,selected,choices,graph,standard,orientation⟩ :=
      stalled_frame_has_Lemma2_standard_orientation stalled refValid finite membership retarget
        simplicial incoming rank order
    obtain ⟨circles,valid,equiv,parents⟩ := standard
    let mag := completeWith reference circles
    have sameParents : graph.parent = mag.directed :=
      funext fun p => funext fun x => propext (parents p x)
    have orientationMAG : BucketOrientation (bucketOf reference) (possibleParent reference) mag.directed selected := by
      rw [← sameParents]
      exact orientation
    have compatible : CompatibleWith mag ⟨graph.parent, Spouses mag⟩ :=
      standard_MAG_view_is_compatible valid sameParents
    have member : DiagramInClass reference graph (Spouses mag) :=
      ⟨mag,valid,MarkovEquivalent.symm equiv,compatible⟩
    let S : V → Prop := fun x => selected x ∧ x ∈ current
    let C : V → Prop := fun x => selected x ∧ x ∈ subTarget
    have below (x : V) (inX : C x) : S x := ⟨inX.1,stalled.strict.subset inX.2⟩
    have localLinks (x : V) (inX : C x) : PAGStalledHedgeLinks.LinksToDistrict mag C x root := by
      by_cases equal : x = root
      · subst x
        exact .inl (.refl _)
      obtain ⟨_, route⟩ := selected_inner_sources_keep_pc_paths_in_same_standard_MAG
        stalled choices refValid membership retarget spouses rank order latest valid equiv orientationMAG x inX.1 inX.2 equal
      exact headed_pc_path_links_back_to_start route rfl ⟨choices.rootIsLatestSource,rootIn⟩ inX
    have children (x : V) (inX : S x) (out : ¬ C x) : HasLinkedChild mag S x :=
      every_outer_source_has_invisible_or_district_child choices refValid membership spouses
        (uniform_visibility_of_standard_completion refValid membership incoming spouses valid equiv)
        incoming retarget valid equiv orientationMAG x inX.1 (fun h => out ⟨inX.1,h⟩)
    have someIntervention : ∃ x, S x ∧ x ∉ target := by
      obtain ⟨x,use,outside⟩ := stalled_frame_sources_include_original_intervention stalled choices whole boundary rank order
      exact ⟨x,⟨use,choices.active x use⟩,outside⟩
    have noInvisible (x y : V) (_ : S x) (_ : S y) (outside : x ∉ target) (inside : ¬ y ∉ target) :
        ¬ InvisibleMAGBow.InvisibleDirectedEdge mag x y := by
      intro unseen
      have originalPossible := standard_parent_is_possible (graph := graph)
        (show StandardDirectedPart reference graph from ⟨circles,valid,equiv,parents⟩)
        ((parents x y).mpr unseen.1)
      exact MAG_invisible_excludes_original_visibility refValid valid equiv unseen
        (visible x y outside (Classical.byContradiction inside) originalPossible)
    obtain ⟨_,contained,innerSpouses,outerIntervenes,outwardChild⟩ :=
      linked_sources_yield_trimmed_districts valid finite
        (show C root from ⟨choices.rootIsLatestSource,rootIn⟩) below localLinks children someIntervention noInvisible
    obtain ⟨_,hedge⟩ := trimmed_IDP_failure_supplies_hedge (graph := graph) (bidirected := Spouses mag)
      ⟨_,outerIntervenes.choose_spec.1⟩ contained
      (fun _ _ left right => mag_spouse_walk_to_typed (innerSpouses _ _ left right))
      (fun x hx notInner => by
        obtain ⟨child,stays,arrow,connected⟩ := outwardChild x hx notInner
        exact ⟨child,stays,(parents x child).mpr arrow,mag_spouse_walk_to_typed connected⟩)
    exact ⟨graph,Spouses mag,member,same_diagram_ordinary_hedge_has_kernel_counterpair
      compatible.symmetric target row hedge (fun _ stays => narrowed stays.1.2) outerIntervenes⟩
  · have failsVisibility :
        ∃ x y, x ∉ target ∧ y ∈ target ∧ possibleParent reference x y ∧ ¬ InvariantVisibility reference x y := by
      apply Classical.byContradiction
      intro none
      apply visible
      intro x y source child edge
      exact Classical.byContradiction (fun no => none ⟨x,y,source,child,edge,no⟩)
    obtain ⟨x,y,source,child,edge,no⟩ := failsVisibility
    exact actual_invisible_crossing_gives_same_diagram_kernel_counterpair
      refValid finite target whole row source child edge no

#print axioms actual_ordinary_IDP_failure_has_same_diagram_kernel_counterpair

end CtfLean.PAGOrdinaryFailureKernelCounterpair
