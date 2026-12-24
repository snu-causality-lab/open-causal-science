import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGCommonEligibleBucketRemoval
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryIDPExecution
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinarySuccessAgreement
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGSemanticLinearBucketOrder
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGActualBucketSimplicial

/-! A successful ordinary Identify call supplies a numerical function of
one kernel. Starting the call at the full graph makes that kernel the
observational table of every compatible positive causal model. -/

namespace CtfLean.PAGOrdinarySuccessExpression

open BowDownward LatentProjection MSeparation LEGResponseRepresentation
open WorldTerms FiniteExogenous KernelSemantics KernelFactorization PAGAncestralMarginal
open PAGStandardAugmentation PAGRootedCompletion PAGParallelBucketPcPaths
open PAGOrdinaryIDPFailureTrace PAGOrdinaryIDPSuccessTrace PAGOrdinaryBoundaryRemoval
open PAGCommonEligibleBucketRemoval PAGOrdinaryRegionDecomposition PAGOrdinarySuccessAgreement
open PAGOrdinaryBranchChecks PAGOrdinaryIDPExecution
open PAGOrdinaryRegionBoundary PAGParallelPcBucketTransfer PAGParallelUniformVisibility
open PAGSemanticCircleBuckets PAGSemanticLinearBucketOrder PAGActualBucketSimplicial
open InvariantMarkBalance SaturatedArrowheadCompleteness P1FromOrientationSupport OrientationRuleSaturation

open private empty_kernel_is_one from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinarySuccessAgreement
open private valid_standard_orientation_exists from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGSemanticCircleBuckets

universe localHeight

variable {V Bucket : Type} [DecidableEq V] [DecidableEq Bucket]
variable {reference : Diagram V} {bucket : V → Bucket} {Value : V → Type}
variable [∀ v, Fintype (Value v)]

/-- The numerical function is chosen before the compatible diagram, the
structural functions, or the exogenous distribution. -/
def CommonKernelEvaluator (reference : Diagram V) (current target : Finset V)
    (evaluate : (Valuation Value → ℝ) → Valuation Value → ℝ) : Prop :=
  ∀ (actual mag : Diagram V), BaseMAG mag → MarkovEquivalent reference mag → CompatibleWith mag actual →
    ∀ (graph : WorldTerms.Graph V) (State : Type), (∀ p x, graph.parent p x ↔ actual.directed p x) →
    ∀ (model : LocalModel.{0, 0, 0, localHeight} Value State graph) (law : FiniteLaw State ℝ),
      (∀ X Y, Nonadjacent (Spouses actual) X Y → Independent (mass law) (model.stateBlock X) (model.stateBlock Y)) →
      (∀ row, 0 < observedMass model.toModel law row) →
      evaluate (kernelMass model.toModel law (· ∈ current)) = kernelMass model.toModel law (· ∈ target)

set_option maxHeartbeats 2500000 in
theorem successful_IDP_trace_has_common_kernel_evaluator
    (refMAG : BaseMAG reference) (finite : Enumerated V)
    (membership : BucketMarks reference bucket) (uniform : UniformPcHead reference bucket)
    (regions : RegionHasNoInvisibleIncoming reference bucket)
    (rank : Bucket → Nat) (distinct : Function.Injective rank)
    (ptOrder : ∀ p x, possibleParent reference p x →
      bucket p ≠ bucket x → rank (bucket p) < rank (bucket x))
    (count : Nat) {current target : Finset V}
    (execution : IdentifySuccessTrace reference bucket current target)
    (covers : ∀ x ∈ current, rank (bucket x) < count) (whole : IsWhole bucket target) :
    ∃ evaluate, CommonKernelEvaluator.{localHeight} (Value := Value) reference current target evaluate := by
  revert covers whole
  induction execution with
  | base_empty _ =>
    intro _ _
    refine ⟨fun _ _ => 1,?_⟩
    intro actual mag valid equiv adm graph State parents model law compatible positive
    funext row
    exact (empty_kernel_is_one model.toModel law row).symm
  | base_equal _ =>
    exact fun _ _ => ⟨id,fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  | @removed current target pivot _ _ _ _ _ eligible _ ih =>
    intro covers whole
    obtain ⟨evaluate, evaluates⟩ := ih (fun x present => covers x (Finset.mem_sdiff.mp present).1) whole
    let next (supplied : Valuation Value → ℝ) :=
      let G := dcPrefixNumerator reference bucket current pivot rank count supplied
      fun row => supplied row / G row * marginalOver (bucketIn current bucket pivot) G row
    refine ⟨fun supplied => evaluate (next supplied),?_⟩
    intro actual mag valid equiv adm graph State parents model law compatible positive
    have removed : next (kernelMass model.toModel law (· ∈ current)) =
        kernelMass model.toModel law (· ∈ current \ bucketIn current bucket pivot) := by
      funext row
      exact (common_dc_prefix_bucket_removal_is_actual_kernel refMAG finite valid equiv adm membership uniform
        parents model law compatible current pivot eligible rank distinct ptOrder count covers positive _ rfl row).symm
    change evaluate (next (kernelMass model.toModel law (· ∈ current))) =
      kernelMass model.toModel law (· ∈ target)
    rw [removed]
    exact evaluates actual mag valid equiv adm graph State parents model law compatible positive
  | @decomposed current target pivot _ _ _ _ _ _ ih =>
    intro covers whole
    let L := region reference bucket target (bucketIn target bucket pivot)
    let R := region reference bucket target (target \ L)
    have toLeft : L ∈ subtargets reference bucket target pivot := List.mem_cons_self
    have toRight : R ∈ subtargets reference bucket target pivot := List.mem_cons_of_mem _ List.mem_cons_self
    have toOverlap : L ∩ R ∈ subtargets reference bucket target pivot :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have leftWhole : IsWhole bucket L := region_keeps_whole_buckets whole
    have rightWhole : IsWhole bucket R := region_keeps_whole_buckets whole
    obtain ⟨left, evaluatesLeft⟩ := ih L toLeft covers leftWhole
    obtain ⟨right, evaluatesRight⟩ := ih R toRight covers rightWhole
    obtain ⟨overlap, evaluatesOverlap⟩ :=
      ih (L ∩ R) toOverlap covers (intersection_keeps_whole_buckets leftWhole rightWhole)
    refine ⟨fun supplied row => left supplied row * right supplied row / overlap supplied row,?_⟩
    intro actual mag valid equiv adm graph State parents model law compatible positive
    funext row
    change left (kernelMass model.toModel law (· ∈ current)) row *
      right (kernelMass model.toModel law (· ∈ current)) row /
      overlap (kernelMass model.toModel law (· ∈ current)) row = _
    rw [evaluatesLeft actual mag valid equiv adm graph State parents model law compatible positive,
      evaluatesRight actual mag valid equiv adm graph State parents model law compatible positive,
      evaluatesOverlap actual mag valid equiv adm graph State parents model law compatible positive]
    exact (region_quotient_is_current_kernel refMAG finite valid equiv adm membership regions whole
      (Finset.filter_subset (fun x => bucket x = bucket pivot) target) model law compatible row (positive row)).symm

/-- The evaluator is obtained from an actual successful finite branch
execution with reflected possible-parent and induced pc tests. -/
theorem execute_true_has_common_kernel_evaluator
    (tests : PairTests reference) (refMAG : BaseMAG reference) (finite : Enumerated V)
    (membership : BucketMarks reference bucket) (uniform : UniformPcHead reference bucket)
    (regions : RegionHasNoInvisibleIncoming reference bucket)
    (rank : Bucket → Nat) (distinct : Function.Injective rank)
    (ptOrder : ∀ p x, possibleParent reference p x →
      bucket p ≠ bucket x → rank (bucket p) < rank (bucket x))
    (count : Nat) {current target : Finset V}
    (covers : ∀ x ∈ current, rank (bucket x) < count)
    (contained : target ⊆ current) (wholeCurrent : IsWhole bucket current) (wholeTarget : IsWhole bucket target)
    (passed : execute tests bucket current target = true) :
    ∃ evaluate, CommonKernelEvaluator.{localHeight} (Value := Value) reference current target evaluate :=
  successful_IDP_trace_has_common_kernel_evaluator refMAG finite membership uniform regions rank distinct ptOrder count
    ((execute_has_traces tests contained wholeCurrent wholeTarget).1 passed) covers wholeTarget

set_option maxHeartbeats 2500000 in
theorem actual_execute_true_has_observational_evaluator [Fintype V]
    [DecidableEq (Quotient (circleSetoid reference))]
    (tests : PairTests reference) (refMAG : BaseMAG reference) (finite : Enumerated V)
    (target : Finset V) (whole : IsWhole (bucketOf reference) target)
    (passed : execute tests (bucketOf reference) Finset.univ target = true) :
    ∃ evaluate : (Valuation Value → ℝ) → Valuation Value → ℝ,
      ∀ (actual mag : Diagram V), BaseMAG mag → MarkovEquivalent reference mag → CompatibleWith mag actual →
        ∀ (graph : WorldTerms.Graph V) (State : Type), (∀ p x, graph.parent p x ↔ actual.directed p x) →
        ∀ (model : LocalModel.{0, 0, 0, localHeight} Value State graph) (law : FiniteLaw State ℝ),
          (∀ X Y, Nonadjacent (Spouses actual) X Y →
            Independent (mass law) (model.stateBlock X) (model.stateBlock Y)) →
          (∀ row, 0 < observedMass model.toModel law row) →
          evaluate (observedMass model.toModel law) = kernelMass model.toModel law (· ∈ target) := by
  have balance := invariant_head_balance_of_orientation_support refMAG finite
    (exhausted_arrowhead_completeness_supplies_orientation_support refMAG finite
      (finite_MAG_exhausted_arrowhead_complete refMAG finite))
  have membership := semantic_buckets_have_exact_circle_adjacencies refMAG balance
  have incoming := semantic_buckets_have_uniform_external_possible_parents refMAG finite balance
  have spouses := semantic_buckets_have_uniform_external_spouses refMAG finite balance
  obtain ⟨_,completed,equiv⟩ := valid_standard_orientation_exists refMAG finite balance
  have uniform := uniform_pc_heads_of_bucket_invariances refMAG membership incoming spouses
    (uniform_visibility_of_standard_completion refMAG membership incoming spouses completed equiv)
  obtain ⟨rank,distinct,ptOrder⟩ := actual_circle_buckets_have_linear_topological_order refMAG finite
  have regions := original_PAG_regions_have_no_invisible_incoming refMAG finite membership
    (actual_circle_buckets_have_two_simplicial_vertices refMAG finite) incoming spouses uniform rank ptOrder
  let count := Finset.univ.sup (rank ∘ bucketOf reference) + 1
  have covers (x : V) (here : x ∈ Finset.univ) : rank (bucketOf reference x) < count :=
    Nat.lt_succ_of_le (Finset.le_sup (f := rank ∘ bucketOf reference) here)
  obtain ⟨evaluate,sound⟩ := execute_true_has_common_kernel_evaluator.{localHeight} (Value := Value)
    tests refMAG finite membership uniform regions rank distinct ptOrder count covers
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ => Finset.mem_univ _) whole passed
  refine ⟨evaluate,?_⟩
  intro actual mag valid same adm graph State parents model law compatible positive
  rw [← full_kernel_is_observation model.toModel law]
  exact sound actual mag valid same adm graph State parents model law compatible positive

#print axioms successful_IDP_trace_has_common_kernel_evaluator
#print axioms execute_true_has_common_kernel_evaluator
#print axioms actual_execute_true_has_observational_evaluator

end CtfLean.PAGOrdinarySuccessExpression
