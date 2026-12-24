import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryInvisibleCrossing
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGSeedFromPAG

/-! A circle edge crossing the ordinary target gives an actual
compatible bow and a positive same-observation kernel counterpair. -/

namespace CtfLean.PAGOrdinaryCutBucket

open WorldTerms FiniteExogenous BowDownward LatentProjection IntrinsicSinks
open LoyalMAGCompletion LoyalHeadSaturatedPaths PAGSemanticCircleBuckets
open PAGOrdinaryBoundaryRemoval PAGRootedCompletion PAGParallelActiveRoutes PAGParallelOrientedRows
open PAGStandardAugmentation PAGOrdinaryKernelHedgeCounterpair PAGBucketReachability
open PAGActualBucketSimplicial PAGSemanticBucketOrder InvariantMarkBalance
open OrientationRuleSaturation P1FromOrientationSupport SaturatedArrowheadCompleteness
open LEGResponseRepresentation

open private CircleAdj from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGSemanticCircleBuckets
open private crossing_pair_is_hedge from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryInvisibleCrossing

variable {V : Type} [Fintype V] [DecidableEq V] {reference : Diagram V}

omit [Fintype V] in
private theorem walk_has_crossing {start stop : V} (target : Finset V)
    (path : Walk (CircleAdj reference) start stop) (outside : start ∉ target) (inside : stop ∈ target) :
    ∃ source child, source ∉ target ∧ child ∈ target ∧ CircleAdj reference source child := by
  induction path with
  | refl => exact (outside inside).elim
  | @tail cursor last route step ih =>
    by_cases present : cursor ∈ target
    · exact ih present
    · exact ⟨cursor,last,present,inside,step⟩

omit [Fintype V] in
theorem cut_has_crossing_circle_edge (target : Finset V) (splits : ¬ IsWhole (bucketOf reference) target) :
    ∃ source child, source ∉ target ∧ child ∈ target ∧ GraphAdj reference source child ∧
      CirclePair reference source child := by
  classical
  by_contra noCrossing
  apply splits
  intro inside outside placed same
  by_contra missed
  have route : Walk (CircleAdj reference) outside inside := Quotient.exact same.symm
  obtain ⟨source,child,away,kept,edge⟩ := walk_has_crossing target route missed placed
  exact noCrossing ⟨source,child,away,kept,edge.1,edge.2⟩

set_option maxHeartbeats 1800000 in
theorem cut_bucket_has_compatible_boundary_bow
    (valid : BaseMAG reference) (finite : Enumerated V) (target : Finset V)
    (splits : ¬ IsWhole (bucketOf reference) target) :
    ∃ (graph : WorldTerms.Graph V) (bidirected : V → V → Prop),
      DiagramInClass reference graph bidirected ∧
        ∃ source child, source ∉ target ∧ child ∈ target ∧ graph.parent source child ∧ bidirected source child := by
  obtain ⟨source,child,outside,inside,adjacency,circle⟩ := cut_has_crossing_circle_edge target splits
  have balance := invariant_head_balance_of_orientation_support valid finite
    (exhausted_arrowhead_completeness_supplies_orientation_support valid finite
      (finite_MAG_exhausted_arrowhead_complete valid finite))
  have membership := semantic_buckets_have_exact_circle_adjacencies valid balance
  have incoming := semantic_buckets_have_uniform_external_possible_parents valid finite balance
  have spouses := semantic_buckets_have_uniform_external_spouses valid finite balance
  obtain ⟨rank,order⟩ := actual_circle_buckets_have_topological_order reference valid finite
  have same := (membership source child adjacency).mpr circle
  have possible : possibleParent reference source child := ⟨adjacency,circle.2⟩
  obtain ⟨graph,standard,orientation⟩ := standard_orientations_of_bucket_marks valid
    (LEGSeedFromPAG.valid_circle_completion valid finite) membership
    (actual_circle_buckets_have_two_simplicial_vertices valid finite) rank order incoming
    (· = source) (singleton_one_per_bucket (bucketOf reference) source)
  have arrow : graph.parent source child :=
    (orientation.internal source child same possible).resolve_right
      (orientation.chosenSource child source rfl same.symm)
  have invisible := internal_possible_parent_is_invisible membership source child same possible
  obtain ⟨bidirected,member,spouse⟩ := standard_selected_augmentation valid membership spouses
    graph (· = source) standard orientation source child rfl invisible arrow
  exact ⟨graph,bidirected,member,source,child,outside,inside,arrow,spouse⟩

theorem cut_bucket_has_same_diagram_kernel_counterpair {Value : V → Type} [∀ v, Fintype (Value v)]
    (valid : BaseMAG reference) (finite : Enumerated V) (target : Finset V)
    (splits : ¬ IsWhole (bucketOf reference) target) (namedRow : Valuation Value) :
    ∃ (graph : WorldTerms.Graph V) (bidirected : V → V → Prop),
      DiagramInClass reference graph bidirected ∧ SameDiagramKernelCounterpair graph bidirected Value target namedRow := by
  obtain ⟨graph,bidirected,member,source,child,outside,inside,arrow,spouse⟩ :=
    cut_bucket_has_compatible_boundary_bow valid finite target splits
  obtain ⟨mag,magValid,equivalent,compatible⟩ := member
  refine ⟨graph,bidirected,⟨mag,magValid,equivalent,compatible⟩,
    same_diagram_ordinary_hedge_has_kernel_counterpair compatible.symmetric target namedRow
      (crossing_pair_is_hedge arrow spouse) ?_ ⟨source,.inl rfl,outside⟩⟩
  rintro _ rfl
  exact inside

#print axioms cut_has_crossing_circle_edge
#print axioms cut_bucket_has_same_diagram_kernel_counterpair

end CtfLean.PAGOrdinaryCutBucket
