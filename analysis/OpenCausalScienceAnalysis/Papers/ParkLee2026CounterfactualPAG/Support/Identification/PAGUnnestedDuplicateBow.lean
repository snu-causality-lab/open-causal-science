import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedBoundaryCounterpair

/-! An invisible unmatched hard input can occur at any retained
response block. The chosen compatible bow gives a counterpair for the
whole original event by a context conflict or an unavailable district. -/

namespace CtfLean.PAGUnnestedDuplicateBow

open WorldTerms BowDownward LatentProjection FiniteExogenous
open PAGActualBucketSimplicial PAGSemanticCircleBuckets
open InvariantMarkBalance SaturatedArrowheadCompleteness P1FromOrientationSupport OrientationRuleSaturation
open PAGRootedCompletion PAGVisibleColliderTransfer PAGStandardAugmentation
open PAGUnnestedNamedRefinement PAGUnnestedBlockRetention PAGUnnestedRetainedDiagram
open PAGUnnestedPrefixContexts PAGUnnestedMaskedBow PAGUnnestedExternalBowCounterpair
open PAGParallelSharedBlocks (Available Blocks resolveInput)
open PAGOneValueFeasibility (OneValue)
open PAGParallelAncestry PAGParallelInvisibleBow PAGKnownDiagramWorlds
open Congruence NormalizedComponentAtoms CanonicalTermDAG TermDAGEvaluation
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource ExecutableUnconditionalDecision
open RationalFailureCounterpairs FullPrimitiveWorldSemantics

open private resolved_literal_is_assigned hard_copy_route_stays_natural from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedMaskedBow
open private actual_hard_parent_remains_literal unmatched_literal_is_not_canonical_output
  from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedBoundaryCounterpair
open private canonical_named_parent_setting from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelContextCounterpair

variable {V : Type} [Fintype V] {Value : V → Type} {n : Nat} {B : V → Type}
variable {worlds : Fin n → HardIntervention Value} {atoms : List (WorldAtom Value n)}
variable {blocks : Blocks (hardPlan worlds) B} {reference : Diagram V}

theorem unmatched_bow_has_original_counterpair [DecidableEq V] [∀ v, Fintype (Value v)]
    {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}
    (belongs : DiagramInClass reference graph bidirected)
    (one : OneValue atoms) (untouched : ∀ atom ∈ atoms, worlds atom.world atom.var = none)
    (fallback : Valuation Value) {p z : V} (arrow : graph.parent p z) (bow : bidirected p z)
    {a : Value p} (target : WorldAtom Value n) (member : target ∈ atoms)
    (assigned : worlds target.world p = some a)
    (unmatched : ∀ w, (⟨w,p,a⟩ : WorldAtom Value n) ∉ atoms)
    (route : ReachWithin graph.parent (fun v => worlds target.world v = none) z target.var) :
    OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) (hardPlan worlds) atoms := by
  classical
  let original := OriginalTerms graph worlds atoms
  let normal := blockAtoms original (fun _ => True)
  have consistent : ¬ Inconsistent original := one_value_untouched_terms_consistent fallback one untouched
  obtain ⟨args,occurs,literal⟩ := actual_hard_parent_remains_literal consistent arrow target member assigned route
  let child : HasNode normal z := ⟨args,occurs⟩
  let block : V → Prop :=
    fun v => HasNode normal v ∧ Walk (biEdge (ambient graph bidirected) (HasNode normal)) z v
  have district : District (ambient graph bidirected) (HasNode normal) block :=
    ⟨z,child,fun _ => Iff.rfl⟩
  have childIn : block z := ⟨child,.refl z⟩
  have compatible := belongs.choose_spec.2.2
  apply of_observational_term_counterpair compatible.symmetric compatible.irreflexive
  apply rejected_structural_query_has_rational_counterpair observationMenu bidirected compatible.symmetric original
  rintro (inconsistent | ⟨_,noCopies,contexts,available⟩)
  · exact consistent inconsistent
  · by_cases parent : HasNode normal p
    · have parentIn : block p := ⟨parent,.tail (.refl z) ⟨child,parent,.inr bow⟩⟩
      have inputLabel := canonical_named_parent_setting normal noCopies arrow occurs literal
      have equal := contexts block district p ((canonical normal).nodeSetting p parent) (.named a)
        (.inl ⟨parent,parentIn,rfl⟩)
        (.inr ⟨z,child,childIn,arrow,inputLabel.symm⟩)
      exact unmatched_literal_is_not_canonical_output consistent untouched unmatched parent equal
    · exact bow_child_district_unavailable arrow bow childIn (fun inScope => parent inScope.1)
        (available block district)

set_option maxHeartbeats 2500000 in
theorem invisible_retained_literal_has_original_counterpair [DecidableEq V] [∀ v, Fintype (Value v)]
    (ref : BaseMAG reference) (finite : Enumerated V) (rank : BucketRank reference)
    (order : ∀ p x, possibleParent reference p x → bucketOf reference p ≠ bucketOf reference x →
      rank (bucketOf reference p) < rank (bucketOf reference x))
    (stable : StableSignatures atoms blocks (possibleParent reference))
    (one : OneValue atoms) (untouched : ∀ atom ∈ atoms, worlds atom.world atom.var = none)
    (fallback : Valuation Value) {p x : V} (source : Available (hardPlan worlds) x)
    (retained : Retained atoms blocks (possibleParent reference) x (blocks x source))
    (edge : possibleParent reference p x) (hidden : ¬ InvariantVisibility reference p x)
    {a : Value p} (hard : resolveInput (hardPlan worlds) source.val p = .inl a)
    (unmatched : ∀ w, (⟨w,p,a⟩ : WorldAtom Value n) ∉ atoms) :
    ∃ (graph : WorldTerms.Graph V) (bidirected : V → V → Prop),
      DiagramInClass reference graph bidirected ∧
      OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) (hardPlan worlds) atoms := by
  obtain ⟨copy,target,value,block,member,route,_⟩ := retained_hard_world_route worlds stable retained
  have still := unmatched_hard_input_preserved stable source copy block.symm edge hard unmatched
  have assigned := resolved_literal_is_assigned worlds still
  obtain ⟨sameWorld,natural⟩ := hard_copy_route_stays_natural worlds route
  have excluded : ¬ (worlds copy.val p = none) := by
    rw [assigned]
    exact Option.some_ne_none _
  have balance := invariant_head_balance_of_orientation_support ref finite
    (exhausted_arrowhead_completeness_supplies_orientation_support ref finite
      (finite_MAG_exhausted_arrowhead_complete ref finite))
  have membership := semantic_buckets_have_exact_circle_adjacencies ref balance
  have incoming := semantic_buckets_have_uniform_external_possible_parents ref finite balance
  have uniform := semantic_buckets_have_uniform_external_spouses ref finite balance
  have standard := standard_orientations_of_bucket_marks ref
    (LEGSeedFromPAG.valid_circle_completion ref finite) membership
    (actual_circle_buckets_have_two_simplicial_vertices ref finite) rank order incoming
  obtain ⟨graph,bidirected,z,belongs,arrow,bow,suffix⟩ :=
    invisible_required_input_realizes_original_mask_bow standard
      (fun _ valid _ _ => standard_parent_is_possible valid) (internal_possible_parent_is_invisible membership)
      (standard_selected_augmentation ref membership uniform) excluded edge hidden natural
  refine ⟨graph,bidirected,belongs,unmatched_bow_has_original_counterpair belongs one untouched fallback
     arrow bow ⟨target.2.val,target.1,value⟩ member ?_ unmatched ?_⟩
  · change worlds target.2.val p = some a
    rwa [← sameWorld]
  · change ReachWithin graph.parent (fun v => worlds target.2.val v = none) z target.1
    rwa [← sameWorld]

#print axioms unmatched_bow_has_original_counterpair
#print axioms invisible_retained_literal_has_original_counterpair

end CtfLean.PAGUnnestedDuplicateBow
