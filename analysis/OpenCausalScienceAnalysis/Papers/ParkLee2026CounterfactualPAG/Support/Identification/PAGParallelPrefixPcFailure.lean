import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPrefixCoverPaths
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelUniformVisibility
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGParallelSameBucketContext
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPcConflict
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGParallelTreatmentBucket

/-! A failed Step 3 yields a positive original-query counterpair in
one actual PAG-compatible causal diagram. -/

namespace CtfLean.PAGParallelPrefixPcFailure

open BowDownward LatentProjection MaximalProjectionCompletion MSeparation LEGMarkSelection LEGMarkEquivalence
open LoyalMAGCompletion LoyalHeadSaturatedPaths PAGVisibleColliderTransfer PAGRootedCompletion
open PAGStandardAugmentation SelectedBucketInvisibleArrow PAGBucketElimination PAGBucketReachability
open PAGParallelAncestry PAGParallelOrientedRows PAGParallelActiveRoutes PAGParallelSharedBlocks
open PAGParallelPrefixMarginals PAGParallelPrefixPc PAGParallelBucketPcPaths PAGParallelPrefixCoverPaths
open PAGParallelPcBucketTransfer PAGParallelUniformVisibility PAGParallelSameBucketContext
open PAGParallelTreatmentBucket
open PAGParallelPcActualPath PAGParallelPcConflict PAGParallelContextEvent PAGParallelRetainedContextRows
open PAGParallelRefinement PAGParallelOccurrences PAGParallelRepeatedRows PAGKnownDiagramWorlds
open CanonicalTermDAG NormalizedComponentAtoms WorldTerms

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}
variable [DecidableEq V] [Fintype V] {Name : V → Type} [∀ v, Fintype (Name v)] {k : Nat} {B : V → Type}

set_option maxHeartbeats 2000000 in
theorem rejected_prefix_pc_has_original_counterpair (query : ParallelQuery Name k)
    (refMAG : BaseMAG reference) (membership : BucketMarks reference bucket)
    (simplicial : TwoSimplicialVertices bucket (possibleParent reference))
    (rank : Bucket → Nat)
    (forward : ∀ p x, possibleParent reference p x → bucket p ≠ bucket x → rank (bucket p) < rank (bucket x))
    (incoming : UniformIncoming bucket (possibleParent reference))
    (spouseInvariant : UniformOutsideSpouses bucket (headSaturated reference))
    (connected : BucketConnected bucket (possibleParent reference))
    (blocks : Blocks query.plan B) (stable : StableSignatures blocks (possibleParent reference))
    (retained : Finset V)
    (reps : RetainedRepresentatives query blocks (possibleParent reference) retained)
    (visible : ∀ x ∈ retained, possibleParent reference query.treatment x →
      InvariantVisibility reference query.treatment x)
    (support : ∀ x, x ∈ retained ↔
      ReachWithin (possibleParent reference) (· ≠ query.treatment) x query.outcome)
    (bucketIndex : V → Nat) (count : Nat)
    (sameIndex : ∀ p x, p ∈ retained → x ∈ retained → (bucket p = bucket x ↔ bucketIndex p = bucketIndex x))
    (order : ∀ p x, p ∈ retained → x ∈ retained → possibleParent reference p x → bucketIndex p ≤ bucketIndex x)
    (level : V → Name query.treatment)
    (levelMatches : ∀ x hx, possibleParent reference query.treatment x →
      level x = hardLabel query (reps.representative x hx).val)
    (fails : ¬ PrefixPcAccepts reference retained bucketIndex count query.treatment level) :
    ∃ graph bidirected, DiagramInClass reference graph bidirected ∧
      OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) query.plan [query.atom] := by
  classical
  unfold PrefixPcAccepts at fails
  push Not at fails
  obtain ⟨i, _, left, right, leftChild, rightChild, different⟩ := fails
  have leftPrefix := (leftChild.1.choose_spec).2.2.1
  have rightPrefix := (rightChild.1.choose_spec).2.2.1
  have leftKept := (Finset.mem_filter.mp leftPrefix).1
  have rightKept := (Finset.mem_filter.mp rightPrefix).1
  have treatmentOutside := visible_input_test_excludes_treatment_bucket membership connected retained
    query.treatment query.outcome support visible
  have separate : bucket left ≠ bucket right := by
    intro same
    apply different
    rw [levelMatches left leftKept leftChild.2, levelMatches right rightKept rightChild.2]
    exact same_bucket_children_have_same_retained_label query bucket (possibleParent reference)
      blocks stable connected retained reps leftKept rightKept same (treatmentOutside right rightKept)
      leftChild.2 rightChild.2
  have finite : FiniteExogenous.Enumerated V := ⟨(Finset.univ : Finset V).toList, by simp⟩
  have complete := LEGSeedFromPAG.valid_circle_completion refMAG finite
  have standard := standard_orientations_of_bucket_marks refMAG complete membership simplicial rank forward incoming
  have noSources : OneSourcePerBucket bucket (fun _ => False) := fun _ _ absent => absent.elim
  obtain ⟨_, hypothetical, _⟩ := standard (fun _ => False) noSources
  obtain ⟨circles, standardMAG, standardEquiv, _⟩ := hypothetical
  have uniformVis := uniform_visibility_of_standard_completion refMAG membership incoming spouseInvariant standardMAG standardEquiv
  have uniformHeads := uniform_pc_heads_of_bucket_invariances refMAG membership incoming spouseInvariant uniformVis
  obtain ⟨_, pc⟩ := prefix_cover_conflicts_have_single_pc_path uniformHeads retained bucketIndex i sameIndex
    order separate leftChild.1 rightChild.1
  obtain ⟨_, narrow⟩ := pc_path_has_distinct_bucket_representatives membership uniformHeads pc separate
  obtain ⟨graph, selectedMAG, valid, equiv, direct, leftActive, rightActive, route⟩ :=
    one_standard_MAG_realizes_retained_pc_path refMAG membership simplicial rank forward incoming spouseInvariant
      (fun x inPrefix => (support x).mp (Finset.mem_filter.mp inPrefix).1) leftPrefix rightPrefix narrow
  have actualParent (p x : V) (edge : graph.parent p x) : possibleParent reference p x := by
    have arrow : selectedMAG.directed p x := direct ▸ edge
    have back := MarkovEquivalent.symm equiv
    refine ⟨(equivalent_same_skeleton refMAG valid back p x).mpr (.inl arrow), ?_⟩
    intro invariant
    rcases invariant selectedMAG valid back with reverse | spouse
    · exact valid.acyclic p x arrow (.tail (.refl x) reverse)
    · exact (valid.ancestral x p spouse).2 (.tail (.refl p) arrow)
  have labels (x : V) (active : HasNode (blockAtoms (originalAtoms (graph := graph) query)
          (fun _ => True)) x) (edge : graph.parent query.treatment x) : HasTreatmentRow query edge (level x) :=
    actual_retained_mechanism_has_prescribed_label query blocks stable actualParent retained reps level
      (fun v inside e => levelMatches v inside (actualParent _ _ e))
      ((normalized_nodes_iff_ancestry query x).mp active) edge
  have leftArrow := (visible left leftKept leftChild.2).1 selectedMAG valid (MarkovEquivalent.symm equiv)
  have rightArrow := (visible right rightKept rightChild.2).1 selectedMAG valid (MarkovEquivalent.symm equiv)
  obtain ⟨bidirected, member, pair⟩ := actual_pc_conflict_has_original_counterpair query valid equiv direct
    level labels leftArrow rightArrow leftActive rightActive different route
  exact ⟨graph, bidirected, member, pair⟩

#print axioms rejected_prefix_pc_has_original_counterpair

end CtfLean.PAGParallelPrefixPcFailure
