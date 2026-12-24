import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryFailureKernelCounterpair
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinarySuccessAgreement
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGActualPrincipalBoundaryPath

/-! Failure of one principal ideal forces the exact original IDP call
on the whole ordinary target to fail. The same fixed-diagram pair
suffices for the argument in both stages. -/

namespace CtfLean.PAGPrincipalFailureToWholeFailure

open BowDownward LatentProjection MSeparation LEGMarkSelection LEGResponseRepresentation
open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open PAGRootedCompletion PAGStandardAugmentation PAGSemanticCircleBuckets PAGSemanticBucketOrder
open PAGActualBucketSimplicial PAGParallelUniformVisibility PAGParallelPcBucketTransfer
open PAGOrdinaryBoundaryRemoval PAGOrdinaryIDPFailureTrace PAGOrdinaryIDPSuccessTrace
open PAGOrdinaryRegionBoundary PAGActualPrincipalBoundaryPath PAGPrincipalIdealBoundary PAGPrecedenceComponents
open PAGSameDiagramBoundaryAgreement PAGOrdinarySuccessAgreement PAGOrdinaryKernelHedgeCounterpair
open PAGOrdinaryFailureKernelCounterpair
open InvariantMarkBalance SaturatedArrowheadCompleteness P1FromOrientationSupport OrientationRuleSaturation

open private valid_standard_orientation_exists from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGSemanticCircleBuckets

variable {V : Type} [Fintype V] [DecidableEq V] {reference : Diagram V}
variable {Value : V → Type} [∀ v, Fintype (Value v)]

set_option maxHeartbeats 2200000 in
/-- The publication's second ordinary IDP call is on the whole target.
No assumption about the principal ideal's hedge vertex lying outside
the whole target is necessary. -/
theorem principal_ideal_failure_refutes_whole_success
    [DecidableEq (Quotient (circleSetoid reference))]
    (refValid : BaseMAG reference) (finite : Enumerated V)
    {retained : Finset V} (whole : IsWhole (bucketOf reference) retained)
    (p : Component reference (· ∈ retained)) (row : Valuation Value)
    (principalFails : IdentifyFailureTrace reference (bucketOf reference) Finset.univ
      (principalTarget reference retained p))
    (succeeded : IdentifySuccessTrace reference (bucketOf reference) Finset.univ retained) : False := by
  classical
  have balance := invariant_head_balance_of_orientation_support refValid finite
    (exhausted_arrowhead_completeness_supplies_orientation_support refValid finite
      (finite_MAG_exhausted_arrowhead_complete refValid finite))
  have marks := semantic_buckets_have_exact_circle_adjacencies refValid balance
  have incoming := semantic_buckets_have_uniform_external_possible_parents refValid finite balance
  have spouses := semantic_buckets_have_uniform_external_spouses refValid finite balance
  obtain ⟨_,standard,equivalent⟩ := valid_standard_orientation_exists refValid finite balance
  have uniform := uniform_pc_heads_of_bucket_invariances refValid marks incoming spouses
    (uniform_visibility_of_standard_completion refValid marks incoming spouses standard equivalent)
  obtain ⟨rank,order⟩ := actual_circle_buckets_have_topological_order reference refValid finite
  have regions := original_PAG_regions_have_no_invisible_incoming refValid finite marks
    (actual_circle_buckets_have_two_simplicial_vertices refValid finite) incoming spouses uniform rank order
  have idealWhole : IsWhole (bucketOf reference) (principalTarget reference retained p) := by
    have boundary := principal_ideal_satisfies_boundary_extraction p marks (semantic_bucket_connected reference) whole
    intro x y inside same
    exact mem_principalTarget.mpr (boundary.1 x y (mem_principalTarget.mp inside) same)
  obtain ⟨graph,bidirected,member,alphabet,_,first,second,observations,contrasts⟩ :=
    actual_ordinary_IDP_failure_has_same_diagram_kernel_counterpair refValid finite
      (principalTarget reference retained p) idealWhole row principalFails
  obtain ⟨mag,valid,equiv,compatible⟩ := member
  let actual : Diagram V := ⟨graph.parent,bidirected⟩
  change CompatibleWith mag actual at compatible
  have firstCompatible (A B : V → Prop) (sep : Nonadjacent (Spouses actual) A B) :=
    first.independent A B ⟨sep.1,fun x y left right => ⟨fun edge => (sep.2 x y left right).1 (.inl edge),
      fun edge => (sep.2 x y left right).2 (.inl edge)⟩⟩
  have secondCompatible (A B : V → Prop) (sep : Nonadjacent (Spouses actual) A B) :=
    second.independent A B ⟨sep.1,fun x y left right => ⟨fun edge => (sep.2 x y left right).1 (.inl edge),
      fun edge => (sep.2 x y left right).2 (.inl edge)⟩⟩
  have observationKernels : kernelMass first.mechanism.toModel first.law (· ∈ (Finset.univ : Finset V)) =
      kernelMass second.mechanism.toModel second.law (· ∈ (Finset.univ : Finset V)) := by
    rw [full_kernel_is_observation,full_kernel_is_observation,observations]
  have agreed := successful_IDP_trace_preserves_same_diagram_kernel_agreement refValid finite valid
    (MarkovEquivalent.symm equiv) compatible (fun _ _ => Iff.rfl) marks regions
    first.mechanism second.mechanism first.law second.law firstCompatible secondCompatible
    first.positive second.positive succeeded whole observationKernels
  have falls := same_diagram_kernel_boundary_agreement refValid finite valid
    (MarkovEquivalent.symm equiv) compatible (fun _ _ => Iff.rfl)
    first.mechanism second.mechanism first.law second.law firstCompatible secondCompatible
    first.positive second.positive (actual_principal_ideal_has_boundary_removal_schedule refValid finite retained whole p) agreed
  exact contrasts (congrFun falls (fun x => alphabet.interpret x (row x)))

theorem principal_ideal_failure_forces_whole_IDP_failure
    [DecidableEq (Quotient (circleSetoid reference))]
    (refValid : BaseMAG reference) (finite : Enumerated V)
    {retained : Finset V} (whole : IsWhole (bucketOf reference) retained)
    (p : Component reference (· ∈ retained)) (row : Valuation Value)
    (principalFails : IdentifyFailureTrace reference (bucketOf reference) Finset.univ
      (principalTarget reference retained p))
    (wholeOutcome : IdentifySuccessTrace reference (bucketOf reference) Finset.univ retained ∨
      IdentifyFailureTrace reference (bucketOf reference) Finset.univ retained) :
    IdentifyFailureTrace reference (bucketOf reference) Finset.univ retained := by
  rcases wholeOutcome with succeeded | failed
  · exact (principal_ideal_failure_refutes_whole_success refValid finite whole p row principalFails succeeded).elim
  · exact failed

#print axioms principal_ideal_failure_refutes_whole_success
#print axioms principal_ideal_failure_forces_whole_IDP_failure

end CtfLean.PAGPrincipalFailureToWholeFailure
