import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryKernelHedgeCounterpair
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGActualBucketSimplicial
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryBoundaryRemoval

/-! The invisible-first-edge case of an ordinary whole-target call
yields a one-bow counterpair for the actual kernel. -/

namespace CtfLean.PAGOrdinaryInvisibleCrossing

open BowDownward LatentProjection LEGResponseRepresentation LoyalHeadSaturatedPaths
open WorldTerms FiniteExogenous IntrinsicSinks IntrinsicKernelPath
open PAGParallelAncestry PAGBucketReachability PAGParallelOrientedRows
open PAGRootedCompletion PAGParallelActiveRoutes PAGVisibleColliderTransfer PAGStandardAugmentation
open SelectedBucketInvisibleArrow PAGParallelHedgeTransfer PAGOrdinaryKernelHedgeCounterpair
open PAGSemanticBucketOrder PAGSemanticCircleBuckets PAGActualBucketSimplicial PAGOrdinaryBoundaryRemoval
open InvariantMarkBalance SaturatedArrowheadCompleteness P1FromOrientationSupport OrientationRuleSaturation

variable {V : Type} [Fintype V] [DecidableEq V] {graph : WorldTerms.Graph V}
variable {Value : V → Type} [∀ v, Fintype (Value v)]

omit [Fintype V] [DecidableEq V] in
private theorem crossing_pair_is_hedge {bidirected : V → V → Prop} {source child : V}
    (arrow : graph.parent source child) (spouse : bidirected source child) :
    HedgeForests (ambient graph bidirected) (· = child) (fun x => x = source ∨ x = child) (· = child) := by
  refine ⟨⟨child,rfl⟩,fun _ h => h,fun _ h => .inr h,?_,?_,?_⟩
  · intro x placed
    rcases placed with equal | equal
    · subst x
      have start : ReachWithin graph.parent (fun x => x = source ∨ x = child) source source := .refl (.inl rfl)
      exact ⟨child,rfl,start.tail arrow (.inr rfl)⟩
    · subst x
      exact ⟨child,rfl,.refl (.inr rfl)⟩
  · rintro _ _ rfl rfl
    exact .refl _
  · rintro _ _ (rfl | rfl) (rfl | rfl)
    · exact .refl _
    · exact .tail (.refl _) ⟨.inl rfl,.inr rfl,.inl spouse⟩
    · exact .tail (.refl _) ⟨.inr rfl,.inl rfl,.inr spouse⟩
    · exact .refl _

set_option maxHeartbeats 1800000 in
theorem actual_invisible_crossing_gives_same_diagram_kernel_counterpair {reference : Diagram V}
    (refValid : BaseMAG reference) (finite : Enumerated V)
    (target : Finset V) (whole : IsWhole (bucketOf reference) target) (row : Valuation Value)
    {source child : V} (intervened : source ∉ target) (outcome : child ∈ target)
    (possible : possibleParent reference source child) (hidden : ¬ InvariantVisibility reference source child) :
    ∃ (graph : WorldTerms.Graph V) (bidirected : V → V → Prop),
      DiagramInClass reference graph bidirected ∧ SameDiagramKernelCounterpair graph bidirected Value target row := by
  have distinct : bucketOf reference source ≠ bucketOf reference child := fun same =>
    intervened (whole child source outcome same.symm)
  have balance := invariant_head_balance_of_orientation_support refValid finite
    (exhausted_arrowhead_completeness_supplies_orientation_support refValid finite
      (finite_MAG_exhausted_arrowhead_complete refValid finite))
  have membership := semantic_buckets_have_exact_circle_adjacencies refValid balance
  have incoming := semantic_buckets_have_uniform_external_possible_parents refValid finite balance
  have paired := semantic_buckets_have_uniform_external_spouses refValid finite balance
  obtain ⟨rank,order⟩ := actual_circle_buckets_have_topological_order reference refValid finite
  let selected : V → Prop := (· = source)
  obtain ⟨graph,standard,orientation⟩ := standard_orientations_of_bucket_marks refValid
    (LEGSeedFromPAG.valid_circle_completion refValid finite) membership
    (actual_circle_buckets_have_two_simplicial_vertices refValid finite) rank order incoming selected
    (singleton_one_per_bucket (bucketOf reference) source)
  have arrow := orientation.outside source child child distinct rfl possible
  obtain ⟨bidirected,member,spouse⟩ := standard_selected_augmentation refValid membership paired
    graph selected standard orientation source child rfl hidden arrow
  obtain ⟨mag,valid,equiv,compat⟩ := member
  refine ⟨graph,bidirected,⟨mag,valid,equiv,compat⟩,same_diagram_ordinary_hedge_has_kernel_counterpair compat.symmetric
    target row (crossing_pair_is_hedge arrow spouse) ?_ ⟨source,.inl rfl,intervened⟩⟩
  rintro _ rfl
  exact outcome

#print axioms actual_invisible_crossing_gives_same_diagram_kernel_counterpair

end CtfLean.PAGOrdinaryInvisibleCrossing
