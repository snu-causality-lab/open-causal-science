import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryRegionBoundary
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGStalledIDPParallelCounterpair
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGSemanticBucketOrder

/-! A structural failure of the exact whole-target IDP call
gives an observational counterpair for the original parallel event. -/

namespace CtfLean.PAGOrdinaryFailureToParallel

open BowDownward LatentProjection MSeparation LoyalMAGCompletion LoyalHeadSaturatedPaths
open WorldTerms FiniteExogenous PAGRootedCompletion PAGStandardAugmentation
open PAGParallelAncestry PAGParallelSharedBlocks PAGParallelContextEvent
open PAGParallelExactPossibleSupport PAGParallelOrientedRows PAGParallelActiveRoutes
open PAGParallelUniformVisibility PAGParallelBucketPcPaths PAGParallelPcBucketTransfer
open PAGBucketElimination SelectedBucketInvisibleArrow PAGVisibleColliderTransfer
open PAGOrdinaryBoundaryInputs PAGOrdinaryBoundaryRemoval
open PAGOrdinaryIDPFailureTrace PAGOrdinaryRegionBoundary PAGStalledIDPParallelCounterpair
open PAGKnownDiagramWorlds PAGSemanticCircleBuckets PAGSemanticBucketOrder
open InvariantMarkBalance SaturatedArrowheadCompleteness P1FromOrientationSupport OrientationRuleSaturation

open private valid_standard_orientation_exists from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGSemanticCircleBuckets

variable {V Bucket : Type} [Fintype V] [DecidableEq V]
variable {Name : V → Type} [∀ v, Fintype (Name v)] {k : Nat} {B : V → Type}
variable {reference : Diagram V} {bucket : V → Bucket}

set_option maxHeartbeats 2500000 in
theorem ordinary_IDP_trace_failure_gives_original_parallel_counterpair
    [DecidableEq Bucket] (query : ParallelQuery Name k)
    (refValid : BaseMAG reference) (finite : Enumerated V)
    (membership : BucketMarks reference bucket)
    (connected : BucketConnected bucket (possibleParent reference))
    (simplicial : TwoSimplicialVertices bucket (possibleParent reference))
    (incoming : UniformIncoming bucket (possibleParent reference))
    (spouses : UniformOutsideSpouses bucket (headSaturated reference))
    (uniform : UniformPcHead reference bucket)
    (rank : Bucket → Nat)
    (ptOrder : ∀ p x, possibleParent reference p x →
      bucket p ≠ bucket x → rank (bucket p) < rank (bucket x))
    (blocks : Blocks query.plan B) (stable : StableSignatures blocks (possibleParent reference))
    (retained : Finset V) (representatives : RetainedRepresentatives query blocks (possibleParent reference) retained)
    (visible : ∀ x ∈ retained, possibleParent reference query.treatment x →
      InvariantVisibility reference query.treatment x)
    (ordinaryFailure : IdentifyFailureTrace reference bucket Finset.univ retained) :
    ∃ (graph : WorldTerms.Graph V) (bidirected : V → V → Prop), DiagramInClass reference graph bidirected ∧
      OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) query.plan [query.atom] := by
  have boundary := actual_parallel_target_has_whole_visible_boundary query membership connected
    blocks stable retained representatives visible
  have exactNames := retained_set_is_treatment_deleted_ancestry query blocks
    (possibleParent reference) stable retained representatives
  have regionClosure := original_PAG_regions_have_no_invisible_incoming
    refValid finite membership simplicial incoming spouses uniform rank ptOrder
  obtain ⟨_,_,terminal,subTarget,terminalBoundary⟩ :=
    failed_IDP_trace_yields_stalled_subtarget regionClosure ordinaryFailure
      (initial := retained) (fun _ => id) boundary.wholeBucket
      (fun _ present outside _ _ => (outside present).elim)
  exact exact_ordinary_stalled_frame_gives_parallel_counterpair query refValid finite membership simplicial
    incoming spouses uniform rank ptOrder terminal exactNames boundary subTarget terminalBoundary

set_option maxHeartbeats 2500000 in
/-- For the actual finite PAG, the bucket and marking invariances
are obtained directly from the checked graph semantics. -/
theorem finite_actual_parallel_ordinary_IDP_failure
    [DecidableEq (Quotient (circleSetoid reference))] (query : ParallelQuery Name k)
    (refValid : BaseMAG reference) (finite : Enumerated V)
    (simplicial : TwoSimplicialVertices (bucketOf reference) (possibleParent reference))
    (blocks : Blocks query.plan B) (stable : StableSignatures blocks (possibleParent reference))
    (retained : Finset V) (representatives : RetainedRepresentatives query blocks (possibleParent reference) retained)
    (visible : ∀ x ∈ retained, possibleParent reference query.treatment x →
      InvariantVisibility reference query.treatment x)
    (ordinaryFailure : IdentifyFailureTrace reference (bucketOf reference) Finset.univ retained) :
    ∃ (graph : WorldTerms.Graph V) (bidirected : V → V → Prop), DiagramInClass reference graph bidirected ∧
      OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) query.plan [query.atom] := by
  have balance := invariant_head_balance_of_orientation_support refValid finite
    (exhausted_arrowhead_completeness_supplies_orientation_support refValid finite
      (finite_MAG_exhausted_arrowhead_complete refValid finite))
  have membership := semantic_buckets_have_exact_circle_adjacencies refValid balance
  have incoming := semantic_buckets_have_uniform_external_possible_parents refValid finite balance
  have spouses := semantic_buckets_have_uniform_external_spouses refValid finite balance
  obtain ⟨_,mag,equiv⟩ := valid_standard_orientation_exists refValid finite balance
  have uniform := uniform_pc_heads_of_bucket_invariances refValid membership incoming spouses
    (uniform_visibility_of_standard_completion refValid membership incoming spouses mag equiv)
  obtain ⟨rank,ptOrder⟩ := actual_circle_buckets_have_topological_order reference refValid finite
  exact ordinary_IDP_trace_failure_gives_original_parallel_counterpair query
    refValid finite membership (semantic_bucket_connected reference) simplicial incoming spouses uniform rank ptOrder
    blocks stable retained representatives visible ordinaryFailure

#print axioms ordinary_IDP_trace_failure_gives_original_parallel_counterpair
#print axioms finite_actual_parallel_ordinary_IDP_failure

end CtfLean.PAGOrdinaryFailureToParallel
