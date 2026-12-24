import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutGeometry
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedOrdinaryFailure
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryIDPExecution

/-!
# Ordinary failure after a successful nested reduction

For the selected standard completion, every inner hedge vertex has
a live representative in the normalized terms of the original plan.
Every variable used by those terms belongs to the returned set.
Thus a trimmed hedge is a failure witness for the full conjunction.
-/

noncomputable section
namespace CtfLean.CutTerms

open Mec.CtfMec Mec.CtfMec.CutSuccess Mec.CtfMec.CutDetection
open BowDownward LatentProjection MSeparation LEGMarkSelection LEGResponseRepresentation
open LoyalMAGCompletion LoyalHeadSaturatedPaths FiniteExogenous WorldTerms IntrinsicSinks IntrinsicKernelPath
open PAGRootedCompletion PAGVisibleColliderTransfer PAGStandardAugmentation PAGInducingVisibility
open PAGSemanticCircleBuckets PAGSemanticBucketOrder PAGActualBucketSimplicial
open PAGParallelUniformVisibility PAGParallelPcBucketTransfer PAGParallelBucketPcPaths PAGBucketReachability
open PAGOrdinaryBoundaryRemoval PAGOrdinaryIDPFailureTrace PAGOrdinaryRegionBoundary
open PAGStalledIDPSourceChoice PAGStalledSelectedInnerPaths PAGStalledSelectedOuterChildren PAGStalledTrimmedDistricts
open PAGOrdinaryTrimmedHedge PAGParallelAncestry PAGParallelHedgeTransfer
open InvariantMarkBalance SaturatedArrowheadCompleteness P1FromOrientationSupport OrientationRuleSaturation
open Congruence NormalizedComponentAtoms CanonicalTermDAG TaggedNormalizedSupport
open PAGKnownDiagramWorlds RationalFailureCounterpairs FullPrimitiveWorldSemantics
open PAGUnnestedNormalizationSupport PAGOrdinaryBranchChecks PAGOrdinaryIDPExecution
open private appears_of_has_node from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedNormalizationSupport
open private valid_standard_orientation_exists from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGSemanticCircleBuckets
open private standard_MAG_view_is_compatible mag_spouse_walk_to_typed from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGStalledIDPParallelCounterpair
open scoped Classical

variable {n : ℕ} {I B : Type} {X : Fin n → Type}
variable {q : Query I B X} {s : Plan q} {g : WorldTerms.Graph (Fin n)}
variable {reference : Diagram (Fin n)}

private theorem used_live {x : Fin n} (i : I)
    (live : Live q s (parents g) i) (used : UsesMechanism x (expr q s g i)) :
    ∃ j, Live q s (parents g) j ∧ q.owner j = x := by
  change x = q.owner i ∨ ∃ p edge, UsesMechanism x (args q s g i p edge) at used
  rcases used with same | ⟨p, edge, child⟩
  · exact ⟨i, live, same.symm⟩
  unfold args at child
  cases eq : s i p with
  | inl a =>
    rw [eq] at child
    exact False.elim child
  | inr j =>
    obtain ⟨j, rfl⟩ := j
    rw [eq] at child
    change UsesMechanism x (build q s g (q.owner j) ⟨j,rfl⟩) at child
    rw [build] at child
    exact used_live j (.supply ⟨j,rfl⟩ live ((parent_mem g).mpr edge) eq) child
termination_by g.rank (q.owner i)
decreasing_by exact g.parentBefore edge

private theorem chosen_iff (q : Query I B X) (x : Fin n) :
    x ∈ CutSuccess.retained q ↔ Chosen q x := by
  simp only [CutSuccess.retained, Finset.mem_filter, Finset.mem_univ, true_and]

variable [Fintype I]

theorem normal_chosen (success : Success q s (parents g)) {x : Fin n}
    (present : HasNode (normal q s g) x) : x ∈ CutSuccess.retained q := by
  obtain ⟨record, mem, used⟩ := appears_of_has_node
    ((normalized_support_eq_original_support (consistent s g) x).mp present)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
  obtain ⟨j, live, rfl⟩ := used_live (q := q) (s := s) (g := g) i (.root (by simpa using hi)) used
  exact (chosen_iff q _).mpr (success.live_chosen live)

omit [Fintype I] in
private theorem live_path (success : Success q s (parents g)) {x y : Fin n}
    (route : ReachWithin g.parent (fun z => q.bucket z = q.bucket x) x y) :
    ∀ i, q.owner i = y → Live q s (parents g) i → ∃ j, Live q s (parents g) j ∧ q.owner j = x := by
  obtain ⟨start, path⟩ := route
  induction path with
  | refl => exact fun i hi live => ⟨i, live, hi⟩
  | @tail p z prior step ih =>
    intro i hi live
    subst z
    have hp : q.bucket p = q.bucket x :=
      (show ReachWithin g.parent (fun t => q.bucket t = q.bucket x) x p from ⟨start,prior⟩).target
    have edge := (parent_mem g).mpr step.1
    have supplied := success.inside i live p edge (hp.trans step.2.symm)
    cases given : s i p with
    | inl a => simp [given, kind] at supplied
    | inr j => exact ih j.val j.property (.supply j live edge given)

def SameBuckets (q : Query I B X) (reference : Diagram (Fin n)) : Prop :=
  ∀ x y, q.bucket x = q.bucket y ↔ bucketOf reference x = bucketOf reference y

omit [Fintype I] in
theorem retained_whole (same : SameBuckets q reference) :
    IsWhole (bucketOf reference) (CutSuccess.retained q) := by
  intro x y hx eq
  rw [chosen_iff, Chosen, ← (same x y).mpr eq]
  exact (chosen_iff q x).mp hx

/-- The selected source reaches the representative inside its own bucket.
Every arrow on that walk supplies a response to a live child. -/
theorem source_present (same : SameBuckets q reference) (success : Success q s (parents g))
    {selected : Fin n → Prop}
    (orientation : BucketOrientation (bucketOf reference) (possibleParent reference) g.parent selected)
    {x : Fin n} (source : selected x) (kept : x ∈ CutSuccess.retained q) :
    HasNode (normal q s g) x := by
  obtain ⟨i, pick⟩ := (chosen_iff q x).mp kept
  have inside := (same x (q.owner i)).mp (success.owner_pick _ _ pick).symm
  have path := selected_reachability orientation source (semantic_bucket_connected reference _ _ inside)
  obtain ⟨j, live, rfl⟩ := live_path success
    (path.weaken (fun z eq => (same z x).mpr eq)) i rfl (success.live_pick _ _ pick)
  exact ⟨_, retained s g live⟩

open PAGRootedBucketOrientation PAGBucketElimination CutGeometry

omit [Fintype I] in
/-- The order chosen by the stalled frame is one of the orders tested by
CUT-REDUCE. Forgetting the source constraint preserves its parent sets. -/
theorem tested_order (F : CutGeometry.Frame reference q.bucket) {selected : Fin n → Prop}
    (single : OneSourcePerBucket (bucketOf reference) selected) :
    ∃ d : F.Order, BucketOrientation (bucketOf reference) (possibleParent reference)
      (F.graph d).parent selected := by
  have chosen : OneSourcePerBucket q.bucket selected :=
    fun x y hx hy eq => single x y hx hy ((F.buckets x y).mp eq)
  obtain ⟨ord⟩ := rooted_elimination_exists_from_simplicial_vertices F.simplicial chosen
  let d : F.Order := {
    position := ord.position
    width := ord.width
    bounded := ord.bounded
    strictWithin := ord.strictWithin
    rootLast := fun _ _ h => False.elim h
    laterNeighborsAdjacent := ord.laterNeighborsAdjacent }
  have O := F.oriented ord
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · exact fun x y eq => O.internal x y ((F.buckets x y).mpr eq)
  · exact fun x y z a b => O.parentsAdjacent x y z ((F.buckets x z).mpr a) ((F.buckets y z).mpr b)
  · exact fun x y hy eq => O.chosenSource x y hy ((F.buckets x y).mpr eq)
  · exact fun x y z diff eq => O.outside x y z (fun h => diff ((F.buckets x y).mp h))
      ((F.buckets y z).mpr eq)

omit [Fintype I] in
/-- An outside parent of a retained bucket cannot be supplied. A literal
therefore appears on its representative. Line 11 forces visibility. -/
theorem boundary_visible (F : CutGeometry.Frame reference q.bucket)
    (setup : Setup q s F.H (InvariantVisibility reference))
    (passed : ¬ Failed q s F.H (InvariantVisibility reference))
    (uniform : UniformIncomingVisibility reference (bucketOf reference)) (d : F.Order)
    (x y : Fin n) (outside : x ∉ CutSuccess.retained q) (inside : y ∈ CutSuccess.retained q)
    (edge : possibleParent reference x y) :
    InvariantVisibility reference x y := by
  obtain ⟨i, pick⟩ := (chosen_iff q y).mp inside
  have same := setup.owner_pick _ _ pick
  have diff : q.bucket x ≠ q.bucket y := by
    intro h
    exact outside ((chosen_iff q x).mpr ⟨i, by rwa [h]⟩)
  have other : q.bucket x ≠ q.bucket (q.owner i) := fun h => diff (h.trans same)
  have actual : x ∈ F.H d (q.owner i) :=
    (parent_mem (F.graph d)).mpr ((F.oriented d).outside x y (q.owner i) diff same.symm edge)
  apply (uniform x y (q.owner i) (fun h => diff ((F.buckets x y).mpr h))
    ((F.buckets y _).mp same.symm) edge).mpr
  by_contra hidden
  cases given : s i x with
  | inl a =>
    exact passed (.inr (.inl ⟨i, x, ⟨d, setup.live_pick d _ _ pick⟩,
      ⟨other, d, actual⟩, hidden, a, given⟩))
  | inr j =>
    exact outside ((chosen_iff q x).mpr (setup.visit d _ _ pick x actual diff (by rw [given]; rfl)))

variable [∀ v, Fintype (X v)] [DecidableEq (Quotient (circleSetoid reference))]

set_option maxHeartbeats 4000000 in
/-- The stalled-frame construction from PAGUnnestedOrdinaryFailure is
applied to the actual tested order. The support argument uses supplied
inputs of the nested plan instead of hard-world ancestry. -/
theorem ordinary_failure (F : CutGeometry.Frame reference q.bucket)
    (setup : Setup q s F.H (InvariantVisibility reference))
    (passed : ¬ Failed q s F.H (InvariantVisibility reference))
    (fails : IdentifyFailureTrace reference (bucketOf reference) Finset.univ (CutSuccess.retained q)) :
    Witness reference q s := by
  classical
  let target := CutSuccess.retained q
  have whole := retained_whole (q := q) F.buckets
  have refValid := F.valid
  have finite : Enumerated (Fin n) := ⟨List.finRange n, fun x => by simp⟩
  have balance := F.balance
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
      (initial := target) (fun _ => id) whole (fun _ valid outside _ _ => (outside valid).elim)
  obtain ⟨root,rootIn,latest,selected,choices⟩ :=
    stalled_frame_has_Lemma2_source_choices stalled membership retarget rank order
  obtain ⟨d,orientation⟩ := tested_order (q := q) F choices.onePerBucket
  let graph := F.graph d
  have success : Success q s (parents graph) := setup.success passed d
  have visible := boundary_visible F setup passed
    (uniform_visibility_of_standard_completion refValid membership incoming spouses seed seedEquiv) d
  have standard : StandardDirectedPart reference graph := F.standard d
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
  let S : Fin n → Prop := fun x => selected x ∧ x ∈ current
  let C : Fin n → Prop := fun x => selected x ∧ x ∈ subTarget
  have below (x : Fin n) (inX : C x) : S x := ⟨inX.1,stalled.strict.subset inX.2⟩
  have localLinks (x : Fin n) (inX : C x) : PAGStalledHedgeLinks.LinksToDistrict mag C x root := by
    by_cases equal : x = root
    · subst x
      exact .inl (.refl _)
    obtain ⟨_, route⟩ := selected_inner_sources_keep_pc_paths_in_same_standard_MAG
      stalled choices refValid membership retarget spouses rank order latest valid equiv orientationMAG x inX.1 inX.2 equal
    exact headed_pc_path_links_back_to_start route rfl ⟨choices.rootIsLatestSource,rootIn⟩ inX
  have children (x : Fin n) (inX : S x) (out : ¬ C x) : HasLinkedChild mag S x :=
    every_outer_source_has_invisible_or_district_child choices refValid membership spouses
      (uniform_visibility_of_standard_completion refValid membership incoming spouses valid equiv)
      incoming retarget valid equiv orientationMAG x inX.1 (fun h => out ⟨inX.1,h⟩)
  have someIntervention : ∃ x, S x ∧ x ∉ target := by
    obtain ⟨x,use,outside⟩ := stalled_frame_sources_include_original_intervention stalled choices whole narrowedBoundary rank order
    exact ⟨x,⟨use,choices.active x use⟩,outside⟩
  have noInvisible (x y : Fin n) (_ : S x) (_ : S y) (outside : x ∉ target) (inside : ¬ y ∉ target) :
      ¬ InvisibleMAGBow.InvisibleDirectedEdge mag x y := by
    intro unseen
    have originalPossible := standard_parent_is_possible (graph := graph)
      (show StandardDirectedPart reference graph from ⟨circles,valid,equiv,parents⟩)
      ((parents x y).mpr unseen.1)
    exact MAG_invisible_excludes_original_visibility refValid valid equiv unseen
      (visible x y outside (Classical.byContradiction inside) originalPossible)
  let inner := RootDistrict mag C root
  let outer := RootDistrict mag S root
  obtain ⟨_,contained,innerSpouses,outerIntervenes,outwardChild⟩ :=
    linked_sources_yield_trimmed_districts valid finite
      (show C root from ⟨choices.rootIsLatestSource,rootIn⟩) below localLinks children someIntervention noInvisible
  obtain ⟨_,hedge⟩ := trimmed_IDP_failure_supplies_hedge (graph := graph) (bidirected := Spouses mag)
    ⟨_,outerIntervenes.choose_spec.1⟩ contained
    (fun _ _ left right => mag_spouse_walk_to_typed (innerSpouses _ _ left right))
    (fun x hx notInner => by
      obtain ⟨child,stays,arrow,connected⟩ := outwardChild x hx notInner
      exact ⟨child,stays,(parents x child).mpr arrow,mag_spouse_walk_to_typed connected⟩)
  have keepsInner (x : Fin n) (stays : inner x) : HasNode (normal q s graph) x :=
    source_present F.buckets success orientation stays.1.1 (narrowed stays.1.2)
  have losesOuter : ∃ x, outer x ∧ ¬ HasNode (normal q s graph) x := by
    obtain ⟨x,inOuter,absent⟩ := outerIntervenes
    exact ⟨x,inOuter, fun node => absent (normal_chosen success node)⟩
  obtain ⟨block,found,unavailable⟩ :=
    surviving_inner_hedge_excludes_intrinsic_district hedge keepsInner losesOuter
  refine ⟨graph,Spouses mag,member,?_⟩
  apply rejected_structural_query_has_rational_counterpair observationMenu (Spouses mag)
    compatible.symmetric (atoms q s graph)
  rintro (inconsistent | ⟨_,_,_,allAvailable⟩)
  · exact consistent s graph inconsistent
  · exact unavailable (allAvailable block found)

theorem execute_failure (F : CutGeometry.Frame reference q.bucket)
    (setup : Setup q s F.H (InvariantVisibility reference))
    (passed : ¬ Failed q s F.H (InvariantVisibility reference)) (tests : PairTests reference)
    (failure : execute tests (bucketOf reference) Finset.univ (CutSuccess.retained q) = false) :
    Witness reference q s :=
  ordinary_failure F setup passed
    ((execute_has_traces tests (Finset.subset_univ _) (fun _ _ _ _ => Finset.mem_univ _)
      (retained_whole (q := q) F.buckets)).2 failure)

#print axioms normal_chosen
#print axioms retained_whole
#print axioms source_present
#print axioms tested_order
#print axioms boundary_visible
#print axioms ordinary_failure
#print axioms execute_failure

end CtfLean.CutTerms
