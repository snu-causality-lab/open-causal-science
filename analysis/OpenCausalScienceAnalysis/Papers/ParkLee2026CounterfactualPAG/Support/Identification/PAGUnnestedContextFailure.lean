import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedRequestedSetting
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedSameBucketCounterpair

/-! A failed prefix-context test gives a positive observational
counterpair for the original hard-world conjunction. The disagreeing
requirements are placed in one compatible district. -/
namespace CtfLean.PAGUnnestedContextFailure

open WorldTerms BowDownward LatentProjection MSeparation LEGMarkSelection LEGResponseRepresentation FiniteExogenous
open LoyalHeadSaturatedPaths SelectedBucketInvisibleArrow
open PAGUnnestedNamedRefinement PAGUnnestedRetainedDiagram PAGUnnestedPrefixContexts
open PAGUnnestedConflictPath PAGUnnestedContextEndpoints PAGUnnestedSelectedPcSources
open PAGUnnestedRequestedSetting PAGUnnestedOrdinaryFailure PAGUnnestedSameBucketCounterpair
open PAGUnnestedExternalBowCounterpair PAGUnnestedNormalizationSupport
open PAGParallelSharedBlocks (Blocks)
open PAGOneValueFeasibility (OneValue)
open PAGRootedCompletion PAGSemanticCircleBuckets PAGStandardAugmentation
open PAGParallelSelectedPcSource PAGParallelBucketPcPaths PAGParallelUniformVisibility PAGParallelPcBucketTransfer
open PAGParallelActiveRoutes PAGParallelAncestry
open Congruence NormalizedComponentAtoms CanonicalTermDAG
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource
open PAGKnownDiagramWorlds RationalFailureCounterpairs FullPrimitiveWorldSemantics
open InvariantMarkBalance SaturatedArrowheadCompleteness P1FromOrientationSupport OrientationRuleSaturation
open private valid_standard_orientation_exists from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGSemanticCircleBuckets

variable {V : Type} [Fintype V] [DecidableEq V] {Value : V → Type} [∀ v, Fintype (Value v)] {n : Nat}
variable {worlds : Fin n → HardIntervention Value} {atoms : List (WorldAtom Value n)}
variable {B : V → Type} {blocks : Blocks (hardPlan worlds) B} {reference : Diagram V}

set_option maxHeartbeats 3000000 in
theorem cross_bucket_context_conflict_has_original_counterpair
    (ref : BaseMAG reference) (finite : Enumerated V)
    (marks : BucketMarks reference (bucketOf reference))
    (incoming : UniformIncoming (bucketOf reference) (possibleParent reference))
    (spouses : UniformOutsideSpouses (bucketOf reference) (headSaturated reference))
    (uniform : UniformPcHead reference (bucketOf reference))
    (rank : BucketRank reference) (distinct : Function.Injective rank)
    (order : ∀ p x, possibleParent reference p x → bucketOf reference p ≠ bucketOf reference x →
      rank (bucketOf reference p) < rank (bucketOf reference x))
    (stable : StableSignatures atoms blocks (possibleParent reference))
    (one : OneValue atoms) (untouched : ∀ atom ∈ atoms, worlds atom.world atom.var = none)
    (unique : OnePerVariable atoms blocks (possibleParent reference))
    (fallback : Valuation Value) (i : Nat) {p s t : V}
    (hs : s ∈ Scope reference atoms blocks) (ht : t ∈ Scope reference atoms blocks)
    (apart : bucketOf reference s ≠ bucketOf reference t)
    (leftCover : Cover reference (Scope reference atoms blocks) rank i s)
    (rightCover : Cover reference (Scope reference atoms blocks) rank i t)
    {u v : Value p ⊕ B p} (left : AtRow p s hs u) (right : AtRow p t ht v) (different : u ≠ v) :
    ∃ graph bidirected, DiagramInClass reference graph bidirected ∧
      OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) (hardPlan worlds) atoms := by
  classical
  obtain ⟨middle,path⟩ := different_buckets_in_prefix_cover_admit_selected_path marks uniform rank distinct order i
    apart leftCover rightCover
  obtain ⟨graph,mag,valid,equiv,parents,orientation,actualPath⟩ :=
    one_standard_MAG_realizes_hard_event_pc_path ref finite marks incoming spouses rank order path
  let source := fun x => x ∈ pathVertices s t middle
  let inside := fun x => x ∈ Prefix reference (Scope reference atoms blocks) rank (i + 1)
  let active := fun x => source x ∧ inside x
  have starts : active s := ⟨List.mem_cons_self,(leftCover.choose_spec).2.2.1⟩
  have stops : active t := ⟨by simp [source,pathVertices],(rightCover.choose_spec).2.2.1⟩
  let level := requestedTerm (reference := reference) (atoms := atoms) (blocks := blocks) fallback p
  have reads {x : V} {hx : x ∈ Scope reference atoms blocks} {term : Value p ⊕ B p} :
      AtRow p x hx term → ReadsCoordinate mag p x := by
    rintro (⟨equal,_⟩ | ⟨edge,noncircle,_⟩)
    · exact .inl equal
    · have outer : bucketOf reference p ≠ bucketOf reference x := fun same =>
        noncircle ⟨edge.1,(marks p x edge.1).mp same⟩
      exact .inr (parents ▸ orientation.outside p x x outer rfl edge)
  have clash : level s ≠ level t := fun equal => different
    ((at_row_is_requested_term ref fallback hs left).symm.trans
      (equal.trans (at_row_is_requested_term ref fallback ht right)))
  obtain ⟨a,b,actual,compatible,actualParents,readsA,readsB,activeA,activeB,localClash,pathAtoB⟩ :=
    actual_conflicting_pc_path_has_one_compatible_district valid active level starts stops (reads left) (reads right)
      clash actualPath
  have shape : (⟨graph.parent,actual.bidirected⟩ : Diagram V) = actual := by
    rw [parents,← actualParents]
  have member : DiagramInClass reference graph actual.bidirected :=
    ⟨mag,valid,equiv,shape.symm ▸ compatible⟩
  refine ⟨graph,actual.bidirected,member,?_⟩
  let original := OriginalTerms graph worlds atoms
  let normal := blockAtoms original (fun _ => True)
  have consistent : ¬ Inconsistent original := one_value_untouched_terms_consistent fallback one untouched
  have retained (x : V) (along : active x) : x ∈ Scope reference atoms blocks :=
    (Finset.mem_filter.mp along.2).1
  have node (x : V) (along : active x) : HasNode normal x :=
    (normalized_support_eq_original_support consistent x).mpr
      ((original_support_iff_hard_world_ancestry x).mpr
        (selected_retained_mechanism_has_actual_query_route stable orientation along.1 (retained x along)))
  let block : V → Prop :=
    fun x => HasNode normal x ∧ Walk (biEdge (ambient graph actual.bidirected) (HasNode normal)) a x
  have district : District (ambient graph actual.bidirected) (HasNode normal) block :=
    ⟨a,node a activeA,fun _ => Iff.rfl⟩
  have hasA : block a := ⟨node a activeA,.refl _⟩
  have hasB : block b := ⟨node b activeB,pathAtoB.lift
    (fun {_ _} e => ⟨node _ e.1,node _ e.2.1,e.2.2⟩)⟩
  have backwards := MarkovEquivalent.symm equiv
  apply of_observational_term_counterpair compatible.symmetric compatible.irreflexive
  apply rejected_structural_query_has_rational_counterpair observationMenu actual.bidirected compatible.symmetric original
  rintro (inconsistent | ⟨_,actualUnique,contexts,_⟩)
  · exact consistent inconsistent
  · obtain ⟨aValue,aRequest,aLabel⟩ := row_setting_reads_canonical_coordinate ref valid backwards parents stable
      orientation consistent one untouched unique actualUnique fallback activeA.1 (retained a activeA)
      (node a activeA) block hasA readsA
    obtain ⟨bValue,bRequest,bLabel⟩ := row_setting_reads_canonical_coordinate ref valid backwards parents stable
      orientation consistent one untouched unique actualUnique fallback activeB.1 (retained b activeB)
      (node b activeB) block hasB readsB
    exact different_settings_are_forced_by_distinct_terms unique localClash
      (fun _ free => free_requested_term_is_retained ref valid backwards fallback (retained a activeA) readsA free)
      (fun _ free => free_requested_term_is_retained ref valid backwards fallback (retained b activeB) readsB free)
      aLabel bLabel (contexts block district p aValue bValue aRequest bRequest)

set_option maxHeartbeats 2600000 in
theorem failed_context_has_original_counterpair
    (ref : BaseMAG reference) (finite : Enumerated V)
    (rank : BucketRank reference) (distinct : Function.Injective rank) (count : Nat)
    (order : ∀ p x, possibleParent reference p x → bucketOf reference p ≠ bucketOf reference x →
      rank (bucketOf reference p) < rank (bucketOf reference x))
    (stable : StableSignatures atoms blocks (possibleParent reference))
    (one : OneValue atoms) (untouched : ∀ atom ∈ atoms, worlds atom.world atom.var = none)
    (unique : OnePerVariable atoms blocks (possibleParent reference))
    (fallback : Valuation Value) (boundary : BoundaryPass reference atoms blocks)
    (failed : ¬ ContextPass reference atoms blocks rank count) :
    ∃ graph bidirected, DiagramInClass reference graph bidirected ∧
      OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) (hardPlan worlds) atoms := by
  classical
  have balance := invariant_head_balance_of_orientation_support ref finite
    (exhausted_arrowhead_completeness_supplies_orientation_support ref finite
      (finite_MAG_exhausted_arrowhead_complete ref finite))
  have marks := semantic_buckets_have_exact_circle_adjacencies ref balance
  obtain ⟨i,p,s,t,hs,ht,_,_,_,_,different,leftCover,rightCover,left,right⟩ :=
    failed_context_has_two_distinct_rows ref unique rank count fallback failed
  by_cases same : bucketOf reference s = bucketOf reference t
  · obtain ⟨external,possible,unlike⟩ := same_bucket_conflict_must_be_two_external_inputs marks hs ht same left right different
    exact same_bucket_conflicting_inputs_have_original_counterpair ref finite rank order stable one untouched unique
      fallback boundary hs ht same external possible unlike
  · have incoming := semantic_buckets_have_uniform_external_possible_parents ref finite balance
    have spouses := semantic_buckets_have_uniform_external_spouses ref finite balance
    obtain ⟨_,seed,seedEq⟩ := valid_standard_orientation_exists ref finite balance
    have uniform := uniform_pc_heads_of_bucket_invariances ref marks incoming spouses
      (uniform_visibility_of_standard_completion ref marks incoming spouses seed seedEq)
    exact cross_bucket_context_conflict_has_original_counterpair ref finite marks incoming spouses uniform
      rank distinct order stable one untouched unique fallback i hs ht same leftCover rightCover left right different

#print axioms cross_bucket_context_conflict_has_original_counterpair
#print axioms failed_context_has_original_counterpair

end CtfLean.PAGUnnestedContextFailure
