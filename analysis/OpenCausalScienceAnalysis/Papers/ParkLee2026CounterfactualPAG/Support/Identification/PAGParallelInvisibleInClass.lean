import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGStandardAugmentation
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGParallelInvisibleBow
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGSeedFromPAG

/-! The invisible-treatment rejection yields a counterpair in the actual
PAG class, including the case where the treatment cuts a circle bucket. -/

namespace CtfLean.PAGParallelInvisibleInClass

open BowDownward LatentProjection MSeparation LEGMarkSelection LEGResponseRepresentation
open LoyalHeadSaturatedPaths SelectedBucketInvisibleArrow PAGBucketElimination
open PAGBucketReachability PAGParallelAncestry PAGParallelOrientedRows
open PAGRootedCompletion PAGParallelActiveRoutes PAGVisibleColliderTransfer
open PAGStandardAugmentation PAGParallelInvisibleOrientation PAGParallelInvisibleBow PAGKnownDiagramWorlds

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}
variable [DecidableEq V] [Fintype V] {Name : V → Type} [∀ v, Fintype (Name v)] {k : Nat}

set_option maxHeartbeats 1000000 in
theorem invisible_retained_input_has_counterpair_in_PAG (query : ParallelQuery Name k)
    (mag : BaseMAG reference)
    (membership : BucketMarks reference bucket)
    (simplicial : TwoSimplicialVertices bucket (possibleParent reference))
    (bucketRank : Bucket → Nat)
    (forward : ∀ p x, possibleParent reference p x → bucket p ≠ bucket x →
      bucketRank (bucket p) < bucketRank (bucket x))
    (incoming : UniformIncoming bucket (possibleParent reference))
    (spouseInvariant : UniformOutsideSpouses bucket (headSaturated reference))
    {child : V} (edge : possibleParent reference query.treatment child)
    (invisible : ¬ InvariantVisibility reference query.treatment child)
    (retained : ReachWithin (possibleParent reference) (· ≠ query.treatment) child query.outcome) :
    ∃ graph bidirected, DiagramInClass reference graph bidirected ∧
      OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) query.plan [query.atom] := by
  have finite : FiniteExogenous.Enumerated V := ⟨(Finset.univ : Finset V).toList, by simp⟩
  have valid := LEGSeedFromPAG.valid_circle_completion mag finite
  have standard := standard_orientations_of_bucket_marks mag valid membership simplicial bucketRank forward incoming
  obtain ⟨graph, bidirected, z, member, arrow, bow, active⟩ :=
    invisible_parent_realizes_treatment_bow standard
      (fun _ allowed _ _ => standard_parent_is_possible allowed)
      (internal_possible_parent_is_invisible membership)
      (standard_selected_augmentation mag membership spouseInvariant) edge invisible retained
  refine ⟨graph, bidirected, member, ?_⟩
  obtain ⟨_, _, _, compatible⟩ := member
  exact treatment_bow_gives_original_counterpair query compatible.symmetric compatible.irreflexive arrow bow active

#print axioms invisible_retained_input_has_counterpair_in_PAG

end CtfLean.PAGParallelInvisibleInClass
