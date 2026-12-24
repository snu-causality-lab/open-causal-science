import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryFailureToParallel
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGActualBucketSimplicial

/-! The actual finite PAG supplies the graph hypotheses for
transferring an ordinary IDP failure trace to the parallel event. -/

namespace CtfLean.PAGActualOrdinaryFailure

open BowDownward LatentProjection WorldTerms FiniteExogenous
open PAGParallelAncestry PAGParallelSharedBlocks PAGParallelContextEvent
open PAGRootedCompletion PAGVisibleColliderTransfer PAGSemanticCircleBuckets
open PAGOrdinaryIDPFailureTrace PAGOrdinaryFailureToParallel PAGActualBucketSimplicial
open PAGStandardAugmentation PAGKnownDiagramWorlds

variable {V : Type} [Fintype V] [DecidableEq V] {reference : Diagram V}
variable {Name : V → Type} [∀ v, Fintype (Name v)] {k : Nat} {B : V → Type}

theorem actual_parallel_event_counterpair_of_ordinary_IDP_failure
    [DecidableEq (Quotient (circleSetoid reference))] (query : ParallelQuery Name k)
    (refValid : BaseMAG reference) (finite : Enumerated V)
    (blocks : Blocks query.plan B) (stable : StableSignatures blocks (possibleParent reference))
    (retained : Finset V) (representatives : RetainedRepresentatives query blocks (possibleParent reference) retained)
    (visible : ∀ x ∈ retained, possibleParent reference query.treatment x →
      InvariantVisibility reference query.treatment x)
    (ordinaryFailure : IdentifyFailureTrace reference (bucketOf reference) Finset.univ retained) :
    ∃ (graph : WorldTerms.Graph V) (bidirected : V → V → Prop), DiagramInClass reference graph bidirected ∧
      OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) query.plan [query.atom] :=
  finite_actual_parallel_ordinary_IDP_failure query refValid finite
    (actual_circle_buckets_have_two_simplicial_vertices refValid finite)
    blocks stable retained representatives visible ordinaryFailure

#print axioms actual_parallel_event_counterpair_of_ordinary_IDP_failure

end CtfLean.PAGActualOrdinaryFailure
