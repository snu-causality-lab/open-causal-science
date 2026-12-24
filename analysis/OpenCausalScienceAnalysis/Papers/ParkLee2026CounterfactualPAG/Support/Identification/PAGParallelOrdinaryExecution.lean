import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryIDPExecution
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGPrincipalFailureToWholeFailure
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGActualOrdinaryFailure

/-! In the retained parallel case, the ordinary solver's computed
principal-ideal failure implies a whole-solver failure and a
counterpair for the original natural-world event. -/
namespace CtfLean.PAGParallelOrdinaryExecution

open BowDownward LatentProjection WorldTerms FiniteExogenous
open PAGSemanticCircleBuckets PAGSemanticBucketOrder PAGActualPrincipalBoundaryPath PAGPrecedenceComponents
open PAGPrincipalIdealBoundary PAGPrincipalFailureToWholeFailure
open PAGOrdinaryBoundaryRemoval PAGOrdinaryIDPFailureTrace PAGOrdinaryIDPSuccessTrace
open PAGOrdinaryBranchChecks PAGOrdinaryIDPExecution PAGActualOrdinaryFailure
open PAGParallelAncestry PAGParallelSharedBlocks PAGParallelContextEvent
open PAGRootedCompletion PAGVisibleColliderTransfer PAGKnownDiagramWorlds PAGStandardAugmentation
open InvariantMarkBalance SaturatedArrowheadCompleteness P1FromOrientationSupport OrientationRuleSaturation

variable {V : Type} [Fintype V] [DecidableEq V] {reference : Diagram V}
variable [DecidableEq (Quotient (circleSetoid reference))]
variable {Name : V → Type} [∀ v, Fintype (Name v)] {k : Nat} {B : V → Type}

omit [DecidableEq V] [DecidableEq (Quotient (circleSetoid reference))] in
private theorem principal_whole (refValid : BaseMAG reference) (finite : Enumerated V)
    {retained : Finset V} (whole : IsWhole (bucketOf reference) retained)
    (p : Component reference (· ∈ retained)) :
    IsWhole (bucketOf reference) (principalTarget reference retained p) := by
  have balance := invariant_head_balance_of_orientation_support refValid finite
    (exhausted_arrowhead_completeness_supplies_orientation_support refValid finite
      (finite_MAG_exhausted_arrowhead_complete refValid finite))
  have marked := semantic_buckets_have_exact_circle_adjacencies refValid balance
  have boundary := principal_ideal_satisfies_boundary_extraction p marked (semantic_bucket_connected reference) whole
  exact fun x y inside same => mem_principalTarget.mpr (boundary.1 x y (mem_principalTarget.mp inside) same)

private theorem solve_full_has_traces (tests : PairTests reference)
    (target : Finset V) (whole : IsWhole (bucketOf reference) target) :
    (execute tests (bucketOf reference) Finset.univ target = true →
      IdentifySuccessTrace reference (bucketOf reference) Finset.univ target) ∧
    (execute tests (bucketOf reference) Finset.univ target = false →
      IdentifyFailureTrace reference (bucketOf reference) Finset.univ target) :=
  execute_has_traces tests (Finset.subset_univ _) (fun _ _ _ _ => Finset.mem_univ _) whole

theorem principal_execution_failure_forces_full_failure (tests : PairTests reference)
    (refValid : BaseMAG reference) (finite : Enumerated V)
    {retained : Finset V} (whole : IsWhole (bucketOf reference) retained)
    (p : Component reference (· ∈ retained))
    (failed : execute tests (bucketOf reference) Finset.univ (principalTarget reference retained p) = false) :
    execute tests (bucketOf reference) Finset.univ retained = false ∧
      IdentifyFailureTrace reference (bucketOf reference) Finset.univ retained := by
  have first := (solve_full_has_traces tests _ (principal_whole refValid finite whole p)).2 failed
  have full := solve_full_has_traces tests retained whole
  cases verdict : execute tests (bucketOf reference) Finset.univ retained with
  | false => exact ⟨rfl,full.2 verdict⟩
  | true =>
    exact (principal_ideal_failure_refutes_whole_success refValid finite whole p
      (Value := fun _ => Bool) (fun _ => false) first (full.1 verdict)).elim

theorem principal_execution_failure_has_original_counterpair (tests : PairTests reference)
    (refValid : BaseMAG reference) (finite : Enumerated V) (query : ParallelQuery Name k)
    (blocks : Blocks query.plan B) (stable : StableSignatures blocks (possibleParent reference))
    (retained : Finset V) (whole : IsWhole (bucketOf reference) retained)
    (reps : RetainedRepresentatives query blocks (possibleParent reference) retained)
    (visible : ∀ x ∈ retained, possibleParent reference query.treatment x →
      InvariantVisibility reference query.treatment x)
    (p : Component reference (· ∈ retained))
    (failed : execute tests (bucketOf reference) Finset.univ (principalTarget reference retained p) = false) :
    ∃ (graph : WorldTerms.Graph V) (bidirected : V → V → Prop), DiagramInClass reference graph bidirected ∧
      OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) query.plan [query.atom] :=
  actual_parallel_event_counterpair_of_ordinary_IDP_failure query refValid finite blocks stable retained reps visible
    (principal_execution_failure_forces_full_failure tests refValid finite whole p failed).2

#print axioms principal_execution_failure_has_original_counterpair

end CtfLean.PAGParallelOrdinaryExecution
