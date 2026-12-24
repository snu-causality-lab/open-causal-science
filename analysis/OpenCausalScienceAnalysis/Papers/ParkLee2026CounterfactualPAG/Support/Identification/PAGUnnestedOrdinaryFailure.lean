import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryFailureKernelCounterpair
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedExternalBowCounterpair

/-! A failed ordinary call with a visible retained boundary yields
an original-event counterpair. The inner hedge's selected sources
remain actual ancestors in their own hard worlds. -/
namespace CtfLean.PAGUnnestedOrdinaryFailure

open BowDownward LatentProjection MSeparation LEGMarkSelection LEGResponseRepresentation
open LoyalMAGCompletion LoyalHeadSaturatedPaths FiniteExogenous WorldTerms IntrinsicSinks IntrinsicKernelPath
open PAGRootedCompletion PAGVisibleColliderTransfer PAGStandardAugmentation PAGInducingVisibility
open PAGSemanticCircleBuckets PAGSemanticBucketOrder PAGActualBucketSimplicial
open PAGParallelUniformVisibility PAGParallelPcBucketTransfer PAGParallelBucketPcPaths PAGBucketReachability
open PAGOrdinaryBoundaryRemoval PAGOrdinaryIDPFailureTrace PAGOrdinaryRegionBoundary
open PAGStalledIDPSourceChoice PAGStalledSelectedInnerPaths PAGStalledSelectedOuterChildren PAGStalledTrimmedDistricts
open PAGOrdinaryTrimmedHedge
open InvariantMarkBalance SaturatedArrowheadCompleteness P1FromOrientationSupport OrientationRuleSaturation

open private valid_standard_orientation_exists from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGSemanticCircleBuckets
open private standard_MAG_view_is_compatible mag_spouse_walk_to_typed from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGStalledIDPParallelCounterpair

open PAGUnnestedNamedRefinement PAGUnnestedBlockRetention PAGUnnestedPrefixContexts
open PAGUnnestedRetainedDiagram PAGUnnestedMaskedBow PAGUnnestedNormalizationSupport
open PAGUnnestedExternalBowCounterpair PAGParallelAncestry PAGParallelHedgeTransfer
open PAGParallelSharedBlocks (Blocks)
open PAGOneValueFeasibility (OneValue)
open Congruence NormalizedComponentAtoms CanonicalTermDAG
open PAGKnownDiagramWorlds RationalFailureCounterpairs FullPrimitiveWorldSemantics

open private hard_copy_route_stays_natural from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedMaskedBow

variable {V : Type} [Fintype V] {Value : V → Type} {n : Nat} {B : V → Type}
variable {reference : Diagram V} {worlds : Fin n → HardIntervention Value}
variable {atoms : List (WorldAtom Value n)} {blocks : Blocks (hardPlan worlds) B}

theorem selected_retained_mechanism_has_actual_query_route
    (stable : StableSignatures atoms blocks (possibleParent reference))
    {graph : WorldTerms.Graph V} {selected : V → Prop}
    (orientation : BucketOrientation (bucketOf reference) (possibleParent reference) graph.parent selected)
    {x : V} (source : selected x) (kept : x ∈ Scope reference atoms blocks) :
    ∃ atom ∈ atoms, ReachWithin graph.parent (fun v => worlds atom.world v = none) x atom.var := by
  obtain ⟨copy,target,value,_,member,route,_⟩ :=
    retained_hard_world_route worlds stable (selected_retained x kept)
  obtain ⟨same,possible⟩ := hard_copy_route_stays_natural worlds route
  exact ⟨⟨target.2.val,target.1,value⟩,member,
    same ▸ selected_reachability orientation source possible⟩

set_option maxHeartbeats 3200000 in
theorem ordinary_failure_has_original_counterpair [DecidableEq V]
    [DecidableEq (Quotient (circleSetoid reference))] [∀ x, Fintype (Value x)]
    (refValid : BaseMAG reference) (finite : Enumerated V)
    (stable : StableSignatures atoms blocks (possibleParent reference))
    (one : OneValue atoms) (untouched : ∀ atom ∈ atoms, worlds atom.world atom.var = none)
    (fallback : Valuation Value) (boundary : BoundaryPass reference atoms blocks)
    (fails : IdentifyFailureTrace reference (bucketOf reference) Finset.univ (Scope reference atoms blocks)) :
    ∃ (graph : WorldTerms.Graph V) (bidirected : V → V → Prop),
      DiagramInClass reference graph bidirected ∧
        OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) (hardPlan worlds) atoms := by
  classical
  let target := Scope reference atoms blocks
  have visible (x y : V) (outside : x ∉ target) (inside : y ∈ target) (edge : possibleParent reference x y) :
      InvariantVisibility reference x y := by
    by_contra hidden
    exact outside (boundary.invisible x y inside edge hidden).choose
  have balance := invariant_head_balance_of_orientation_support refValid finite
    (exhausted_arrowhead_completeness_supplies_orientation_support refValid finite
      (finite_MAG_exhausted_arrowhead_complete refValid finite))
  have membership := semantic_buckets_have_exact_circle_adjacencies refValid balance
  have incoming := semantic_buckets_have_uniform_external_possible_parents refValid finite balance
  have spouses := semantic_buckets_have_uniform_external_spouses refValid finite balance
  have simplicial := actual_circle_buckets_have_two_simplicial_vertices refValid finite
  obtain ⟨_,seed,seedEquiv⟩ := valid_standard_orientation_exists refValid finite balance
  have retarget := uniform_pc_heads_of_bucket_invariances refValid membership incoming spouses
    (uniform_visibility_of_standard_completion refValid membership incoming spouses seed seedEquiv)
  obtain ⟨rank,order⟩ := actual_circle_buckets_have_topological_order reference refValid finite
  have regions := original_PAG_regions_have_no_invisible_incoming
    refValid finite membership simplicial incoming spouses retarget rank order
  obtain ⟨current,subTarget,stalled,narrowed,narrowedBoundary⟩ :=
    failed_IDP_trace_yields_stalled_subtarget regions fails
      (initial := target) (fun _ => id) boundary.whole (fun _ valid outside _ _ => (outside valid).elim)
  obtain ⟨root,rootIn,latest,selected,choices,graph,standard,orientation⟩ :=
    stalled_frame_has_Lemma2_standard_orientation stalled refValid finite membership retarget
      simplicial incoming rank order
  obtain ⟨circles,valid,equiv,parents⟩ := standard
  let mag := completeWith reference circles
  have sameParents : graph.parent = mag.directed :=
    funext fun p => funext fun x => propext (parents p x)
  have orientationMAG : BucketOrientation (bucketOf reference) (possibleParent reference) mag.directed selected := by
    rw [← sameParents]
    exact orientation
  have compatible : CompatibleWith mag ⟨graph.parent, Spouses mag⟩ :=
    standard_MAG_view_is_compatible valid sameParents
  have member : DiagramInClass reference graph (Spouses mag) :=
    ⟨mag,valid,MarkovEquivalent.symm equiv,compatible⟩
  let S : V → Prop := fun x => selected x ∧ x ∈ current
  let C : V → Prop := fun x => selected x ∧ x ∈ subTarget
  have below (x : V) (inX : C x) : S x := ⟨inX.1,stalled.strict.subset inX.2⟩
  have localLinks (x : V) (inX : C x) : PAGStalledHedgeLinks.LinksToDistrict mag C x root := by
    by_cases equal : x = root
    · subst x
      exact .inl (.refl _)
    obtain ⟨_, route⟩ := selected_inner_sources_keep_pc_paths_in_same_standard_MAG
      stalled choices refValid membership retarget spouses rank order latest valid equiv orientationMAG x inX.1 inX.2 equal
    exact headed_pc_path_links_back_to_start route rfl ⟨choices.rootIsLatestSource,rootIn⟩ inX
  have children (x : V) (inX : S x) (out : ¬ C x) : HasLinkedChild mag S x :=
    every_outer_source_has_invisible_or_district_child choices refValid membership spouses
      (uniform_visibility_of_standard_completion refValid membership incoming spouses valid equiv)
      incoming retarget valid equiv orientationMAG x inX.1 (fun h => out ⟨inX.1,h⟩)
  have someIntervention : ∃ x, S x ∧ x ∉ target := by
    obtain ⟨x,use,outside⟩ := stalled_frame_sources_include_original_intervention stalled choices boundary.whole narrowedBoundary rank order
    exact ⟨x,⟨use,choices.active x use⟩,outside⟩
  have noInvisible (x y : V) (_ : S x) (_ : S y) (outside : x ∉ target) (inside : ¬ y ∉ target) :
      ¬ InvisibleMAGBow.InvisibleDirectedEdge mag x y := by
    intro unseen
    have originalPossible := standard_parent_is_possible (graph := graph)
      (show StandardDirectedPart reference graph from ⟨circles,valid,equiv,parents⟩)
      ((parents x y).mpr unseen.1)
    exact MAG_invisible_excludes_original_visibility refValid valid equiv unseen
      (visible x y outside (Classical.byContradiction inside) originalPossible)
  let I := RootDistrict mag C root
  let O := RootDistrict mag S root
  obtain ⟨_,contained,innerSpouses,outerIntervenes,outwardChild⟩ :=
    linked_sources_yield_trimmed_districts valid finite
      (show C root from ⟨choices.rootIsLatestSource,rootIn⟩) below localLinks children someIntervention noInvisible
  obtain ⟨_,hedge⟩ := trimmed_IDP_failure_supplies_hedge (graph := graph) (bidirected := Spouses mag)
    ⟨_,outerIntervenes.choose_spec.1⟩ contained
    (fun _ _ left right => mag_spouse_walk_to_typed (innerSpouses _ _ left right))
    (fun x hx notInner => by
      obtain ⟨child,stays,arrow,connected⟩ := outwardChild x hx notInner
      exact ⟨child,stays,(parents x child).mpr arrow,mag_spouse_walk_to_typed connected⟩)
  let original := OriginalTerms graph worlds atoms
  let normal := blockAtoms original (fun _ => True)
  have consistent : ¬ Inconsistent original := one_value_untouched_terms_consistent fallback one untouched
  have keepsInner (x : V) (stays : I x) : HasNode normal x :=
    (normalized_support_eq_original_support consistent x).mpr
      ((original_support_iff_hard_world_ancestry x).mpr
        (selected_retained_mechanism_has_actual_query_route stable orientation stays.1.1 (narrowed stays.1.2)))
  have losesOuter : ∃ x, O x ∧ ¬ HasNode normal x := by
    obtain ⟨x,inOuter,absent⟩ := outerIntervenes
    refine ⟨x,inOuter,?_⟩
    intro appeared
    obtain ⟨atom,member,route⟩ := (original_support_iff_hard_world_ancestry x).mp
      ((normalized_support_eq_original_support consistent x).mp appeared)
    have legal : ∀ p x, graph.parent p x → possibleParent reference p x :=
      fun _ _ => standard_parent_is_possible (show StandardDirectedPart reference graph from ⟨circles,valid,equiv,parents⟩)
    exact absent (actual_natural_ancestor_retained legal atom member route)
  obtain ⟨block,found,unavailable⟩ := surviving_inner_hedge_excludes_intrinsic_district hedge keepsInner losesOuter
  refine ⟨graph,Spouses mag,member,?_⟩
  apply of_observational_term_counterpair compatible.symmetric compatible.irreflexive
  apply rejected_structural_query_has_rational_counterpair observationMenu (Spouses mag) compatible.symmetric original
  rintro (inconsistent | ⟨_,_,_,allAvailable⟩)
  · exact consistent inconsistent
  · exact unavailable (allAvailable block found)

#print axioms selected_retained_mechanism_has_actual_query_route
#print axioms ordinary_failure_has_original_counterpair

end CtfLean.PAGUnnestedOrdinaryFailure
