import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryTouchingDistrictRemoval
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGStalledSelectedOuterChildren
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPrefixMarginals

/-! The class-wide dc-component group and the actual priorScope districts
that determine whether a priorScope factor can depend on the removed bucket. -/

namespace CtfLean.PAGOrdinaryDcGroupPrefixes

open BowDownward LatentProjection MSeparation MaximalProjectionCompletion
open AridInducingPaths NestedIntrinsicClosure LEGResponseRepresentation FiniteExogenous
open PAGRootedCompletion PAGParallelPrefixPc PAGParallelBucketPcPaths PAGParallelPrefixCoverPaths
open PAGSemanticCircleBuckets PAGOrdinaryActualBucketRemoval PAGOrdinaryIDPFailureTrace
open PAGOrdinaryTouchingDistrictRemoval PAGParallelPrefixMarginals PAGPrincipalIrreducibleRegions

open private shorten_walk relax_path_marks from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPrefixCoverPaths
open private pc_symmetric from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGPrincipalIrreducibleRegions
open private replace_bucket_path_start from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelBucketPcPaths
open private first_edge_into_latest_bucket from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGStalledIDPSourceChoice
open private pc_path_final_incidence from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGStalledSelectedOuterChildren

variable {V Bucket : Type} {reference actual : Diagram V} {bucket : V → Bucket}

def DcEdge (reference : Diagram V) (scope : V → Prop) (p x : V) : Prop :=
  scope p ∧ scope x ∧ PcIncidence reference p true x true

def DcGroup (reference : Diagram V) (current remove : Finset V) (x : V) : Prop :=
  x ∈ current ∧ ∃ root ∈ remove, Ancestor (DcEdge reference (· ∈ current)) x root

private theorem dc_route_is_headed_walk {scope : V → Prop} {x y : V}
    (path : Ancestor (DcEdge reference scope) x y) :
    x = y ∨ ∃ middle, PcWalk reference scope x true y true middle := by
  induction path with
  | refl => exact .inl rfl
  | tail _ edge ih =>
    rcases ih with rfl | ⟨_,before⟩
    · exact .inr ⟨[],.single edge.2.2⟩
    · exact .inr ⟨_,before.join rfl edge.1 (.single edge.2.2)⟩

private theorem headed_path_is_dc_route {scope : V → Prop} {x y : V} {a b : Bool} {middle : List V}
    (path : BucketPcPath reference bucket scope x a y b middle) (first : a = true) (last : b = true)
    (inX : scope x) (inY : scope y) :
    Ancestor (DcEdge reference scope) x y := by
  induction path with
  | single _ edge =>
    exact .tail (.refl _) ⟨inX,inY,edge.1,edge.2.1,edge.2.2.1,
      fun _ => edge.2.2.2.1 first,fun _ => edge.2.2.2.2 last⟩
  | prepend _ _ _ edge inNext _ ih =>
    exact ancestor_trans (.tail (.refl _) ⟨inX,inNext,edge.1,edge.2.1,edge.2.2.1,
      fun _ => edge.2.2.2.1 first,edge.2.2.2.2⟩) (ih rfl last inNext inY)

private theorem pc_path_to_walk {scope : V → Prop} {x y : V} {a b : Bool} {middle : List V}
    (path : PcPath reference scope x a y b middle) : PcWalk reference scope x a y b middle := by
  induction path with
  | single _ edge => exact .single edge
  | prepend _ _ _ edge held _ ih => exact .prepend edge held ih

variable [DecidableEq Bucket]

private theorem eligible_rejects_invisible_last_incidence
    {current priorScope : Finset V} {pivot removed outside : V}
    (subset : priorScope ⊆ current)
    (eligible : Eligible reference current (bucketIn current bucket pivot))
    (inB : removed ∈ bucketIn current bucket pivot) (inPrefix : outside ∈ priorScope)
    (separate : bucket removed ≠ bucket outside)
    (edge : PcIncidence reference removed false outside true)
    (notHead : ¬ LoyalMAGCompletion.InvariantHead reference outside removed) : False := by
  have stays : outside ∈ current := subset inPrefix
  have notB : outside ∉ bucketIn current bucket pivot := fun put =>
    separate ((Finset.mem_filter.mp inB).2.trans (Finset.mem_filter.mp put).2.symm)
  exact eligible removed inB outside stays notB ⟨edge.1,notHead⟩
    ⟨(Finset.mem_filter.mp inB).1,stays,.inr ⟨[],
      .single (fun equal => separate (congrArg bucket equal))
        ⟨edge.1,edge.2.1,edge.2.2.1,nofun,nofun⟩⟩⟩

set_option maxHeartbeats 2100000 in
theorem prefix_district_meeting_removed_bucket_has_latest_vertex_in_dc_group
    {mag : Diagram V} (refMAG : BaseMAG reference) (finite : Enumerated V) (targetMAG : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag) (adm : CompatibleWith mag actual)
    (membership : PAGStandardAugmentation.BucketMarks reference bucket) (uniform : UniformPcHead reference bucket)
    {current priorScope : Finset V} (subset : priorScope ⊆ current) (pivot : V)
    (eligible : Eligible reference current (bucketIn current bucket pivot))
    {z r : V} (inZ : z ∈ priorScope) (inR : r ∈ priorScope) (inRemove : r ∈ bucketIn current bucket pivot)
    (spouses : Ancestor (WithinSpouse actual (· ∈ priorScope)) z r)
    (rank : Bucket → Nat)
    (ptOrder : ∀ p x, possibleParent reference p x →
      bucket p ≠ bucket x → rank (bucket p) < rank (bucket x))
    (latest : ∀ x ∈ priorScope, rank (bucket x) ≤ rank (bucket z)) :
    DcGroup reference current (bucketIn current bucket pivot) z := by
  classical
  have zCurrent := subset inZ
  refine ⟨zCurrent,?_⟩
  by_cases same : bucket z = bucket r
  · exact ⟨z,Finset.mem_filter.mpr ⟨zCurrent,same.trans (Finset.mem_filter.mp inRemove).2⟩,.refl _⟩
  have related := finite_actual_class_districts_in_original_pc refMAG finite actual mag targetMAG equiv adm
    (· ∈ priorScope) z r inZ inR spouses
  obtain ⟨_,_,equal | ⟨_,route⟩⟩ := related
  · exact (same (congrArg bucket equal)).elim
  obtain ⟨_,short⟩ := pc_path_has_distinct_bucket_representatives membership uniform route same
  have intoZ := first_edge_into_latest_bucket rank ptOrder latest inR short
  rcases pc_path_final_incidence membership inZ intoZ with intoBoth |
    ⟨w,prefixW,leavesR,edge,tail,_⟩
  · exact ⟨r,inRemove,LEGMarkSelection.ancestor_mono
      (fun ⦃_ _⦄ h => ⟨subset h.1,subset h.2.1,h.2.2⟩)
      (headed_path_is_dc_route intoBoth rfl rfl inZ inR)⟩
  · exact (eligible_rejects_invisible_last_incidence subset eligible inRemove prefixW leavesR edge tail).elim

private theorem possible_child_cannot_have_headed_pc_route_to_removed_bucket
    (membership : PAGStandardAugmentation.BucketMarks reference bucket) (uniform : UniformPcHead reference bucket)
    {current : Finset V} {pivot source child r : V}
    (eligible : Eligible reference current (bucketIn current bucket pivot))
    (sourceIn : source ∈ bucketIn current bucket pivot) (childIn : child ∈ current)
    (childOut : child ∉ bucketIn current bucket pivot) (possible : possibleParent reference source child)
    (rIn : r ∈ bucketIn current bucket pivot)
    {b : Bool} {middle : List V} (path : PcWalk reference (· ∈ current) r true child b middle) : False := by
  have rs : bucket r = bucket source :=
    (Finset.mem_filter.mp rIn).2.trans (Finset.mem_filter.mp sourceIn).2.symm
  have apart : bucket r ≠ bucket child := fun eq =>
    childOut (Finset.mem_filter.mpr ⟨childIn,eq.symm.trans (Finset.mem_filter.mp rIn).2⟩)
  obtain ⟨_,simple⟩ := shorten_walk path (fun eq => apart (congrArg bucket eq))
  obtain ⟨_,short⟩ := pc_path_has_distinct_bucket_representatives membership uniform simple apart
  have final := (replace_bucket_path_start uniform (a := false) short rs).is_pc_path
  exact eligible source sourceIn child childIn childOut possible
    ⟨(Finset.mem_filter.mp sourceIn).1,childIn,.inr ⟨_,relax_path_marks final nofun nofun⟩⟩

set_option maxHeartbeats 2500000 in
theorem no_removed_parent_of_dc_group_touched_prefix_district
    {mag : Diagram V} (refMAG : BaseMAG reference) (finite : Enumerated V) (targetMAG : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag) (adm : CompatibleWith mag actual)
    (membership : PAGStandardAugmentation.BucketMarks reference bucket) (uniform : UniformPcHead reference bucket)
    {current priorScope : Finset V} (subset : priorScope ⊆ current) (pivot : V)
    (eligible : Eligible reference current (bucketIn current bucket pivot))
    {source w z : V} (removed : source ∈ bucketIn current bucket pivot)
    (outsideW : w ∉ bucketIn current bucket pivot) (outsideZ : z ∉ bucketIn current bucket pivot)
    (inW : w ∈ priorScope) (inZ : z ∈ priorScope)
    (group : DcGroup reference current (bucketIn current bucket pivot) z)
    (spouses : Ancestor (WithinSpouse actual (· ∈ priorScope)) z w)
    (rank : Bucket → Nat)
    (ptOrder : ∀ p x, possibleParent reference p x →
      bucket p ≠ bucket x → rank (bucket p) < rank (bucket x))
    (latest : ∀ x ∈ priorScope, rank (bucket x) ≤ rank (bucket z)) :
    ¬ actual.directed source w := by
  classical
  intro arrow
  have possible := actual_parent_is_possible refMAG targetMAG equiv adm arrow
  obtain ⟨zCurrent,r,removedR,dc⟩ := group
  obtain equal | ⟨_,dcWalk⟩ := dc_route_is_headed_walk dc
  · exact outsideZ (equal.symm ▸ removedR)
  have different : bucket z ≠ bucket r := fun eq =>
    outsideZ (Finset.mem_filter.mpr ⟨zCurrent,eq.trans (Finset.mem_filter.mp removedR).2⟩)
  have contradiction {b : Bool} {middle : List V}
      (path : PcWalk reference (· ∈ current) r true w b middle) :=
    possible_child_cannot_have_headed_pc_route_to_removed_bucket membership uniform eligible
      removed (subset inW) outsideW possible removedR path
  by_cases same : bucket z = bucket w
  · obtain ⟨_,short⟩ := shorten_walk dcWalk (fun eq => different (congrArg bucket eq))
    obtain ⟨_,bucketPath⟩ := pc_path_has_distinct_bucket_representatives membership uniform short different
    exact contradiction ((pc_path_to_walk (replace_bucket_path_start uniform (a := true) bucketPath same).is_pc_path).reverse)
  have related := finite_actual_class_districts_in_original_pc refMAG finite actual mag targetMAG equiv adm
    (· ∈ priorScope) z w inZ inW spouses
  obtain ⟨_,_,equal | ⟨_,path⟩⟩ := related
  · exact same (congrArg bucket equal)
  obtain ⟨_,short⟩ := pc_path_has_distinct_bucket_representatives membership uniform path same
  have headed := first_edge_into_latest_bucket rank ptOrder latest inW short
  have lifts {s t : V} {a b : Bool} {middle : List V}
      (walk : PcWalk reference (· ∈ priorScope) s a t b middle) :
      PcWalk reference (· ∈ current) s a t b middle := by
    induction walk with
    | single edge => exact .single edge
    | prepend edge kept _ ih => exact .prepend edge (subset kept) ih
  exact contradiction (dcWalk.reverse.join rfl zCurrent (lifts (pc_path_to_walk headed.is_pc_path)))

theorem dc_group_retains_whole_buckets
    (membership : PAGStandardAugmentation.BucketMarks reference bucket) (uniform : UniformPcHead reference bucket)
    {current : Finset V} {pivot z w : V} (group : DcGroup reference current (bucketIn current bucket pivot) z)
    (inW : w ∈ current) (same : bucket z = bucket w) :
    DcGroup reference current (bucketIn current bucket pivot) w := by
  classical
  obtain ⟨_,r,inR,route⟩ := group
  refine ⟨inW,?_⟩
  by_cases equal : bucket z = bucket r
  · exact ⟨w,Finset.mem_filter.mpr ⟨inW,same.symm.trans (equal.trans (Finset.mem_filter.mp inR).2)⟩,
      .refl _⟩
  obtain sameVertex | ⟨_,walk⟩ := dc_route_is_headed_walk route
  · exact (equal (congrArg bucket sameVertex)).elim
  obtain ⟨_,path⟩ := shorten_walk walk (fun sameVertex => equal (congrArg bucket sameVertex))
  obtain ⟨_,short⟩ := pc_path_has_distinct_bucket_representatives membership uniform path equal
  exact ⟨r,inR,headed_path_is_dc_route (replace_bucket_path_start uniform (a := true) short same)
    rfl rfl inW (Finset.mem_filter.mp inR).1⟩

#print axioms dc_group_retains_whole_buckets
#print axioms prefix_district_meeting_removed_bucket_has_latest_vertex_in_dc_group
#print axioms no_removed_parent_of_dc_group_touched_prefix_district

end CtfLean.PAGOrdinaryDcGroupPrefixes
