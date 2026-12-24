import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGParallelInvisibleInClass
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedBoundaryFailure
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGActualBucketSimplicial

/-! The selected-source one-bow argument permits the original hard
world's entire intervention set. The temporarily admitted source is
absent from the directed continuation after its first retained child. -/
namespace CtfLean.PAGUnnestedMaskedBow

open WorldTerms BowDownward LatentProjection FiniteExogenous
open PAGActualBucketSimplicial PAGSemanticCircleBuckets
open InvariantMarkBalance SaturatedArrowheadCompleteness P1FromOrientationSupport OrientationRuleSaturation
open IntrinsicSinks
open PAGParallelAncestry PAGBucketReachability PAGParallelOrientedRows PAGParallelActiveRoutes
open PAGParallelInvisibleOrientation PAGStandardAugmentation
open PAGRootedCompletion PAGVisibleColliderTransfer
open PAGUnnestedNamedRefinement PAGUnnestedBlockRetention PAGUnnestedRetainedDiagram
open PAGUnnestedBoundaryFailure PAGUnnestedPrefixContexts
open PAGParallelSharedBlocks (Available Blocks resolveInput)
open PAGParallelQuotientSupport (Copy rawEdge)

variable {V Bucket : Type} {bucket : V → Bucket} {possible : V → V → Prop}

private theorem masked_prefix_or_exit {allowed : V → Prop} {s v t : V}
    (same : bucket v = bucket s) (edge : possible s v) (route : ReachWithin possible allowed v t) :
    ∃ w, allowed w ∧
      ReachWithin possible (fun x => (x = s ∨ allowed x) ∧ bucket x = bucket s) s w ∧
      (w = t ∨ ImmediateExit bucket possible allowed w t) := by
  let active := fun x => (x = s ∨ allowed x) ∧ bucket x = bucket s
  have first : ReachWithin possible active s v :=
    (ReachWithin.refl (allowed := active) ⟨.inl rfl,rfl⟩).tail edge ⟨.inr route.1,same⟩
  obtain ⟨start,walk⟩ := route
  induction walk with
  | refl => exact ⟨v,start,first,.inl rfl⟩
  | @tail previous last walked next ih =>
    obtain ⟨w,admitted,part,stopped | went⟩ := ih
    · subst w
      by_cases localStep : bucket last = bucket s
      · exact ⟨last,next.2,part.tail next.1 ⟨.inr next.2,localStep⟩,.inl rfl⟩
      · exact ⟨previous,admitted,part,.inr ⟨admitted,last,
          fun equal => localStep (equal.symm.trans part.target.2),next.1,ReachWithin.refl next.2⟩⟩
    · obtain ⟨retained,entry,across,link,rest⟩ := went
      exact ⟨w,admitted,part,.inr ⟨retained,entry,across,link,rest.tail next.1 next.2⟩⟩

private theorem selected_masked_first_edge {graph : WorldTerms.Graph V} {selected allowed : V → Prop}
    (orientation : BucketOrientation bucket possible graph.parent selected)
    {s v t : V} (chosen : selected s) (excluded : ¬ allowed s)
    (same : bucket v = bucket s) (edge : possible s v) (route : ReachWithin possible allowed v t) :
    ∃ z, bucket z = bucket s ∧ graph.parent s z ∧ ReachWithin graph.parent allowed z t := by
  obtain ⟨w,admitted,beforeExit,after⟩ := masked_prefix_or_exit same edge route
  have oriented := reaches_inside_source_bucket orientation chosen beforeExit
  obtain ⟨z,first,remaining⟩ :=
    (first_edge oriented.2).resolve_left (fun equal => excluded (equal ▸ admitted))
  have segment : ReachWithin graph.parent (fun x => (x = s ∨ allowed x) ∧ bucket x = bucket s) z w :=
    ⟨first.2,remaining⟩
  have before : ReachWithin graph.parent allowed z w :=
    (reach_after_rank (graph.parentBefore first.1) segment).weaken
      (fun _ h => h.1.1.resolve_left h.2)
  have beyond : ReachWithin graph.parent allowed w t := by
    rcases after with rfl | ⟨keep,entry,across,link,rest⟩
    · exact ReachWithin.refl admitted
    · exact reaches_after_immediate_exit orientation keep link across rest
  exact ⟨z,first.2.2,first.1,before.trans beyond⟩

theorem invisible_required_input_realizes_original_mask_bow
    {compatible : WorldTerms.Graph V → Prop} {invisible : V → V → Prop}
    {augmented : WorldTerms.Graph V → (V → V → Prop) → Prop}
    (choose : SelectedOrientations bucket possible compatible)
    (respects : ∀ graph, compatible graph → ∀ a b, graph.parent a b → possible a b)
    (internalInvisible : ∀ a b, bucket a = bucket b → possible a b → invisible a b)
    (augment : InvisibleEdgeAugmentation bucket possible invisible compatible augmented)
    {allowed : V → Prop} {source child outcome : V}
    (absent : ¬ allowed source) (input : possible source child) (hidden : invisible source child)
    (retained : ReachWithin possible allowed child outcome) :
    ∃ graph bidirected z, augmented graph bidirected ∧ graph.parent source z ∧
      bidirected source z ∧ ReachWithin graph.parent allowed z outcome := by
  classical
  by_cases same : bucket source = bucket child
  · obtain ⟨graph, admissible, orientation⟩ :=
      choose (· = source) (singleton_one_per_bucket bucket source)
    obtain ⟨z, inSame, first, route⟩ :=
      selected_masked_first_edge orientation rfl absent same.symm input retained
    have firstHidden := internalInvisible source z inSame.symm (respects graph admissible _ _ first)
    obtain ⟨bidirected, allowedClass, bow⟩ := augment graph _ admissible orientation source z rfl firstHidden first
    exact ⟨graph, bidirected, z, allowedClass, first, bow, route⟩
  · obtain ⟨graph, admissible, orientation⟩ :=
      choose (fun x => x = source ∨ x = child) (pair_one_per_bucket same)
    have first := orientation.outside source child child same rfl input
    obtain ⟨bidirected, allowedClass, bow⟩ := augment graph _ admissible orientation source child
      (.inl rfl) hidden first
    exact ⟨graph, bidirected, child, allowedClass, first, bow, selected_reachability orientation (.inr rfl) retained⟩

variable {Value : V → Type} {n : Nat}

private theorem hard_copy_live (worlds : Fin n → HardIntervention Value)
    {x : V} (copy : Available (hardPlan worlds) x) : worlds copy.val x = none := by
  cases actual : worlds copy.val x with
  | none => rfl
  | some a =>
    have imposs : (Assignment.hard a : Assignment Value copy.val x) = .unassigned := by
      simpa [hardPlan,actual] using copy.property
    cases imposs

private theorem resolved_literal_is_assigned (worlds : Fin n → HardIntervention Value)
    {p : V} {world : Fin n} {a : Value p}
    (hard : resolveInput (hardPlan worlds) world p = .inl a) : worlds world p = some a := by
  cases actual : worlds world p with
  | none =>
    have other := PAGParallelRefinement.resolved_when_unassigned (hard_plan_unassigned actual)
    have impossible := hard.symm.trans other
    cases impossible
  | some b =>
    have assign : hardPlan worlds world p = .hard b := by simp [hardPlan,actual]
    have equal := Sum.inl.inj (hard.symm.trans (PAGParallelRefinement.resolved_when_hard assign))
    cases equal
    rfl

private theorem hard_copy_route_stays_natural (worlds : Fin n → HardIntervention Value)
    {s t : Copy (hardPlan worlds)} (route : Walk (rawEdge possible) s t) :
    s.2.val = t.2.val ∧ ReachWithin possible (fun x => worlds s.2.val x = none) s.1 t.1 := by
  induction route with
  | refl => exact ⟨rfl,ReachWithin.refl (hard_copy_live worlds s.2)⟩
  | @tail previous last _ edge ih =>
    have same : s.2.val = last.2.val := ih.1.trans (hard_plan_resolved_copy_same_world edge.2)
    have live : worlds s.2.val last.1 = none := same.symm ▸ hard_copy_live worlds last.2
    exact ⟨same,ih.2.tail edge.1 live⟩

variable [Fintype V]
variable {B : V → Type} {reference : Diagram V}
variable {worlds : Fin n → HardIntervention Value} {atoms : List (WorldAtom Value n)}
variable {blocks : Blocks (hardPlan worlds) B}

theorem unmatched_input_exposes_hard_world_natural_route
    (stable : StableSignatures atoms blocks (possibleParent reference))
    {p x : V} (hx : x ∈ Scope reference atoms blocks)
    (edge : possibleParent reference p x) {a : Value p}
    (hard : resolveInput (hardPlan worlds) (selectedCopy x hx).val p = .inl a)
    (unmatched : ∀ w, (⟨w,p,a⟩ : WorldAtom Value n) ∉ atoms) :
    ∃ (world : Fin n) (target : WorldAtom Value n),
      worlds world p = some a ∧ target ∈ atoms ∧ target.world = world ∧
      ReachWithin (possibleParent reference) (fun v => worlds world v = none) x target.var := by
  obtain ⟨copy,target,value,block,member,route,_⟩ :=
    retained_hard_world_route worlds stable (selected_retained x hx)
  have same : blocks x (selectedCopy x hx) = blocks x copy :=
    (selected_copy_block x hx).trans block.symm
  have inWorld := unmatched_hard_input_preserved stable (selectedCopy x hx) copy same edge hard unmatched
  obtain ⟨sameWorld,natural⟩ := hard_copy_route_stays_natural worlds route
  exact ⟨copy.val,⟨target.2.val,target.1,value⟩,
    resolved_literal_is_assigned worlds inWorld,member,sameWorld.symm,natural⟩

set_option maxHeartbeats 1500000 in
theorem hard_world_invisible_slot_has_compatible_bow [DecidableEq V]
    (referenceValid : BaseMAG reference) (finite : Enumerated V)
    (rank : BucketRank reference)
    (order : ∀ p x, possibleParent reference p x → bucketOf reference p ≠ bucketOf reference x →
      rank (bucketOf reference p) < rank (bucketOf reference x))
    (stable : StableSignatures atoms blocks (possibleParent reference))
    {p x : V} (hx : x ∈ Scope reference atoms blocks)
    (edge : possibleParent reference p x) (hidden : ¬ InvariantVisibility reference p x)
    {a : Value p} (hard : resolveInput (hardPlan worlds) (selectedCopy x hx).val p = .inl a)
    (unmatched : ∀ w, (⟨w,p,a⟩ : WorldAtom Value n) ∉ atoms) :
    ∃ (graph : WorldTerms.Graph V) (bidirected : V → V → Prop) (z : V)
      (world : Fin n) (target : WorldAtom Value n),
      DiagramInClass reference graph bidirected ∧ graph.parent p z ∧ bidirected p z ∧
      worlds world p = some a ∧ target ∈ atoms ∧ target.world = world ∧
      ReachWithin graph.parent (fun v => worlds world v = none) z target.var := by
  obtain ⟨world,target,assignment,present,inWorld,route⟩ :=
    unmatched_input_exposes_hard_world_natural_route stable hx edge hard unmatched
  have blocked : worlds world p ≠ none := fun free => by rw [assignment] at free; cases free
  have balance := invariant_head_balance_of_orientation_support referenceValid finite
    (exhausted_arrowhead_completeness_supplies_orientation_support referenceValid finite
      (finite_MAG_exhausted_arrowhead_complete referenceValid finite))
  have membership := semantic_buckets_have_exact_circle_adjacencies referenceValid balance
  have simplicial := actual_circle_buckets_have_two_simplicial_vertices referenceValid finite
  have incoming := semantic_buckets_have_uniform_external_possible_parents referenceValid finite balance
  have uniform := semantic_buckets_have_uniform_external_spouses referenceValid finite balance
  have standard := standard_orientations_of_bucket_marks referenceValid
    (LEGSeedFromPAG.valid_circle_completion referenceValid finite) membership simplicial rank order incoming
  obtain ⟨graph,bidirected,z,belongs,arrow,bow,remaining⟩ :=
    invisible_required_input_realizes_original_mask_bow standard
      (fun _ valid _ _ => standard_parent_is_possible valid) (internal_possible_parent_is_invisible membership)
      (standard_selected_augmentation referenceValid membership uniform) blocked edge hidden route
  exact ⟨graph,bidirected,z,world,target,belongs,arrow,bow,assignment,present,inWorld,remaining⟩

set_option maxHeartbeats 1500000 in
theorem failed_boundary_has_compatible_bow [DecidableEq V]
    (referenceValid : BaseMAG reference) (finite : Enumerated V)
    (rank : BucketRank reference)
    (order : ∀ p x, possibleParent reference p x → bucketOf reference p ≠ bucketOf reference x →
      rank (bucketOf reference p) < rank (bucketOf reference x))
    (stable : StableSignatures atoms blocks (possibleParent reference))
    (unique : OnePerVariable atoms blocks (possibleParent reference))
    (one : PAGOneValueFeasibility.OneValue atoms)
    (untouched : ∀ atom ∈ atoms, worlds atom.world atom.var = none)
    (failed : ¬ BoundaryPass reference atoms blocks) :
    ∃ (graph : WorldTerms.Graph V) (bidirected : V → V → Prop) (p z : V)
      (world : Fin n) (a : Value p) (target : WorldAtom Value n),
      DiagramInClass reference graph bidirected ∧ graph.parent p z ∧ bidirected p z ∧
      worlds world p = some a ∧ target ∈ atoms ∧ target.world = world ∧
      (∀ w, (⟨w,p,a⟩ : WorldAtom Value n) ∉ atoms) ∧
      ReachWithin graph.parent (fun v => worlds world v = none) z target.var := by
  obtain ⟨p,x,hx,a,edge,hidden,_,hard,unmatched⟩ :=
    failing_boundary_has_hard_input unique one
      (fun atom mem => hard_plan_unassigned (untouched atom mem)) failed
  obtain ⟨g,bidirected,z,world,target,belongs,arrow,bow,assignment,present,inWorld,route⟩ :=
    hard_world_invisible_slot_has_compatible_bow referenceValid finite rank order stable hx edge hidden hard unmatched
  exact ⟨g,bidirected,p,z,world,a,target,belongs,arrow,bow,assignment,present,inWorld,unmatched,route⟩

#print axioms invisible_required_input_realizes_original_mask_bow
#print axioms unmatched_input_exposes_hard_world_natural_route
#print axioms failed_boundary_has_compatible_bow

end CtfLean.PAGUnnestedMaskedBow
