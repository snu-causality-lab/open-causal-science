import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinarySuccessExpression
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGParallelOrdinaryExecution
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGFinitePrefixPcFormula

/-! Successful principal-ideal extractions read one observational
source. Their shared weight formula supplies the ordinary kernel used
in the final parallel event formula. -/

namespace CtfLean.PAGParallelSuccessExpression

open BowDownward LatentProjection MSeparation LEGResponseRepresentation
open WorldTerms FiniteExogenous KernelSemantics KernelFactorization PAGAncestralMarginal SinkKernels
open PAGSemanticCircleBuckets PAGSemanticBucketOrder PAGActualPrincipalBoundaryPath PAGPrecedenceComponents PAGPrincipalIdealWeights
open PAGParallelOrdinaryExecution PAGOrdinarySuccessExpression PAGOrdinaryBranchChecks
open PAGOrdinaryIDPExecution PAGOrdinaryBoundaryRemoval
open PAGParallelAncestry PAGParallelSharedBlocks PAGParallelContextEvent
open PAGOrdinaryBoundaryInputs PAGParallelExactPossibleSupport
open PAGParallelPrefixPc PAGParallelFormula PAGParallelRefinement PAGFinitePrefixPcFormula
open PAGRootedCompletion PAGVisibleColliderTransfer
open InvariantMarkBalance SaturatedArrowheadCompleteness P1FromOrientationSupport OrientationRuleSaturation
open scoped BigOperators

open private principal_whole from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGParallelOrdinaryExecution

universe localHeight

variable {V : Type} [Fintype V] [DecidableEq V] {reference : Diagram V}
variable [DecidableEq (Quotient (circleSetoid reference))]
variable {Value : V → Type} [∀ v, Fintype (Value v)] {k : Nat} {B : V → Type}

set_option maxHeartbeats 2500000 in
/-- All executed principal calls use the same observational table before
their recovered kernels are combined by the strict-predecessor weights. -/
theorem successful_principal_executions_recover_ordinary_kernel
    (tests : PairTests reference) (refMAG : BaseMAG reference) (finite : Enumerated V)
    (retained : Finset V) (whole : IsWhole (bucketOf reference) retained)
    (passed : ∀ p : Component reference (· ∈ retained),
      execute tests (bucketOf reference) Finset.univ (principalTarget reference retained p) = true) :
    ∃ evaluate : (Valuation Value → ℝ) → Valuation Value → ℝ,
      ∀ (actual mag : Diagram V), BaseMAG mag → MarkovEquivalent reference mag → CompatibleWith mag actual →
        ∀ (graph : WorldTerms.Graph V) (State : Type), (∀ p x, graph.parent p x ↔ actual.directed p x) →
        ∀ (model : LocalModel.{0, 0, 0, localHeight} Value State graph) (law : FiniteLaw State ℝ),
          (∀ X Y, Nonadjacent (Spouses actual) X Y →
            Independent (mass law) (model.stateBlock X) (model.stateBlock Y)) →
          (∀ row, 0 < observedMass model.toModel law row) →
          evaluate (observedMass model.toModel law) = kernelMass model.toModel law (· ∈ retained) := by
  choose evaluate sound using fun p : Component reference (· ∈ retained) =>
    actual_execute_true_has_observational_evaluator.{localHeight} (Value := Value)
      tests refMAG finite _ (principal_whole refMAG finite whole p) (passed p)
  refine ⟨fun supplied row => ∏ p : Component reference (· ∈ retained),
    weight (fun q => evaluate q supplied row) p,?_⟩
  intro actual mag valid equiv adm graph State parents model law compatible positive
  apply exact_ordinary_kernel_from_principal_ideals reference (· ∈ retained) refMAG finite valid equiv adm
    model law compatible positive
  intro p
  have source := sound p actual mag valid equiv adm graph State parents model law compatible positive
  have sameScope : (· ∈ principalTarget reference retained p) = vertices reference (· ∈ retained) (principal p) :=
    funext fun _ => propext mem_principalTarget
  simpa only [sameScope] using source

/-- The unique retained representative supplies a treatment level;
outside the retained scope the level is immaterial. -/
def retainedTreatmentLabel (query : ParallelQuery Value k) (blocks : Blocks query.plan B)
    (retained : Finset V) (reps : RetainedRepresentatives query blocks (possibleParent reference) retained)
    (x : V) : Value query.treatment :=
  if inside : x ∈ retained then hardLabel query (reps.representative x inside).val
  else query.hardReceiving

set_option maxHeartbeats 3000000 in
/-- The actual successful ordinary principal calls and the Step 3 test
give one observation-based function for the original parallel event. -/
theorem successful_parallel_one_call_has_observational_evaluator
    (tests : PairTests reference) (refMAG : BaseMAG reference) (finite : Enumerated V)
    (query : ParallelQuery Value k) (blocks : Blocks query.plan B)
    (stable : StableSignatures blocks (possibleParent reference))
    (retained : Finset V) (reps : RetainedRepresentatives query blocks (possibleParent reference) retained)
    (visible : ∀ x ∈ retained, possibleParent reference query.treatment x →
      InvariantVisibility reference query.treatment x)
    (passed : ∀ p : Component reference (· ∈ retained),
      execute tests (bucketOf reference) Finset.univ (principalTarget reference retained p) = true)
    (rank : Quotient (circleSetoid reference) → Nat)
    (ptOrder : ∀ p x, possibleParent reference p x →
      bucketOf reference p ≠ bucketOf reference x → rank (bucketOf reference p) < rank (bucketOf reference x))
    (count : Nat) (covers : ∀ x ∈ retained, rank (bucketOf reference x) < count)
    (accepts : PrefixPcAccepts reference retained (rank ∘ bucketOf reference) count query.treatment
      (retainedTreatmentLabel query blocks retained reps)) :
    ∃ evaluate : (Valuation Value → ℝ) → Valuation Value → ℝ,
      ∀ (actual mag : Diagram V), BaseMAG mag → MarkovEquivalent reference mag → CompatibleWith mag actual →
        ∀ (graph : WorldTerms.Graph V) (State : Type), (∀ p x, graph.parent p x ↔ actual.directed p x) →
        ∀ (model : LocalModel.{0, 0, 0, localHeight} Value State graph) (law : FiniteLaw State ℝ),
          (∀ X Y, Nonadjacent (Spouses actual) X Y →
            Independent (mass law) (model.stateBlock X) (model.stateBlock Y)) →
          (∀ row, 0 < observedMass model.toModel law row) → ∀ row,
          evaluate (observedMass model.toModel law) row =
            mass law (fun state => worldEventHolds (runWorld (runHard model.toModel state) query.plan) [query.atom]) := by
  have balance := invariant_head_balance_of_orientation_support refMAG finite
    (exhausted_arrowhead_completeness_supplies_orientation_support refMAG finite
      (finite_MAG_exhausted_arrowhead_complete refMAG finite))
  have marks := semantic_buckets_have_exact_circle_adjacencies refMAG balance
  have boundary := actual_parallel_target_has_whole_visible_boundary query marks
    (semantic_bucket_connected reference) blocks stable retained reps visible
  have excluded : query.treatment ∉ retained := fun inside =>
    ((retained_set_is_treatment_deleted_ancestry query blocks (possibleParent reference)
      stable retained reps query.treatment).mp inside).1 rfl
  obtain ⟨recover,recovers⟩ := successful_principal_executions_recover_ordinary_kernel.{localHeight} (Value := Value)
    tests refMAG finite retained boundary.wholeBucket passed
  let index := rank ∘ bucketOf reference
  let level := retainedTreatmentLabel query blocks retained reps
  let context := prefixTreatmentLevel reference retained index query.treatment level query.hardReceiving
  refine ⟨fun supplied row =>
    marginalOver (retained.erase query.outcome) (parallelProduct retained index (recover supplied) count
      query.treatment context) (setValue row query.outcome query.outcomeValue),?_⟩
  intro actual mag valid equiv adm graph State parents model law compatible positive row
  have topological (p x : V) (_ : p ∈ retained) (_ : x ∈ retained)
      (edge : actual.directed p x) : index p ≤ index x := by
    by_cases same : bucketOf reference p = bucketOf reference x
    · exact le_of_eq (congrArg rank same)
    · exact le_of_lt (ptOrder p x (actual_parent_is_possible refMAG valid equiv adm edge) same)
  exact one_call_formula_of_finite_step3 query refMAG finite valid equiv adm blocks stable parents retained
    reps index count covers topological model law compatible positive (recover (observedMass model.toModel law))
    (recovers actual mag valid equiv adm graph State parents model law compatible positive) excluded level
    (fun x hx _ => by simp [level,retainedTreatmentLabel,hx]) accepts row

#print axioms successful_principal_executions_recover_ordinary_kernel
#print axioms successful_parallel_one_call_has_observational_evaluator

end CtfLean.PAGParallelSuccessExpression
