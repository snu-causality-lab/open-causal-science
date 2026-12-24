import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGSelectedDistrictPc
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryIDPFailureTrace
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPcActualPath
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGLoyalMAGToPc

/-! The region of a seed set has no incoming invisible arrowhead
from its original induced scope, as in R-42 supplementary Lemma 4. -/

namespace CtfLean.PAGOrdinaryRegionBoundary

open BowDownward LatentProjection MSeparation LoyalMAGCompletion LoyalHeadSaturatedPaths
open PAGRootedCompletion PAGStandardAugmentation PAGParallelPrefixPc PAGParallelBucketPcPaths
open PAGParallelPrefixCoverPaths PAGParallelSelectedPcSource PAGParallelPcActualPath
open PAGBucketReachability PAGBucketElimination PAGParallelActiveRoutes
open SelectedBucketInvisibleArrow PAGSelectedDistrictPc PAGStalledHedgeLinks
open PAGLoyalMAGToPc PAGOrdinaryIDPFailureTrace PAGOrdinaryBoundaryRemoval FiniteExogenous

open private shorten_walk relax_path_marks from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPrefixCoverPaths
open private transfer_selected_path from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPcActualPath

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}

private theorem pc_prefix_to_interior {inside : V → Prop} {s t v : V} {a b : Bool} {middle : List V}
    (path : PcPath reference inside s a t b middle) (vertex : v ∈ middle) :
    inside v ∧ ∃ prefixRoute, PcWalk reference inside s a v true prefixRoute := by
  induction path with
  | single _ _ => exact (List.not_mem_nil vertex).elim
  | prepend _ _ _ edge active _ ih =>
    rcases List.mem_cons.mp vertex with rfl | later
    · exact ⟨active,[],.single edge⟩
    · obtain ⟨held,_,before⟩ := ih later
      exact ⟨held,_,.prepend edge active before⟩

private theorem selected_vertices_of_path_lie_in_region
    {current seed : Finset V} {s t : V} {middle : List V}
    (path : BucketPcPath reference bucket (· ∈ current) s false t false middle)
    (source : s ∈ seed) (inS : s ∈ current) (inT : t ∈ current) :
    ∀ x ∈ pathVertices s t middle, x ∈ region reference bucket current seed := by
  classical
  intro x atVertex
  have regionOf {v : V} (there : v ∈ current) (pc : PcRelated reference (· ∈ current) s v) :
      v ∈ region reference bucket current seed :=
    mem_region.mpr ⟨there,s,source,v,there,rfl,pc⟩
  rcases List.mem_cons.mp atVertex with rfl | remaining
  · exact regionOf inS ⟨inS,inS,.inl rfl⟩
  rcases List.mem_append.mp remaining with between | ending
  · by_cases same : s = x
    · subst x
      exact regionOf inS ⟨inS,inS,.inl rfl⟩
    obtain ⟨held,_,before⟩ := pc_prefix_to_interior path.is_pc_path between
    obtain ⟨short,route⟩ := shorten_walk before same
    exact regionOf held ⟨inS,held,.inr ⟨short,relax_path_marks route nofun nofun⟩⟩
  · have same := List.mem_singleton.mp ending
    subst x
    exact regionOf inT ⟨inS,inT,.inr ⟨middle,path.is_pc_path⟩⟩

private theorem add_region_outside_to_path_selection {current seed : Finset V}
    {s t p : V} {middle : List V}
    (path : BucketPcPath reference bucket (· ∈ current) s false t false middle)
    (source : s ∈ seed) (inS : s ∈ current) (inT : t ∈ current)
    (whole : IsWhole bucket current)
    (outside : p ∉ region reference bucket current seed) :
    OneSourcePerBucket bucket (fun x => x = p ∨ x ∈ pathVertices s t middle) := by
  have distinct (x : V) (onPath : x ∈ pathVertices s t middle) :
      bucket x ≠ bucket p :=
    fun equal => outside (region_keeps_whole_buckets whole x p
      (selected_vertices_of_path_lie_in_region path source inS inT x onPath) equal)
  rintro x y (rfl | fromX) (rfl | fromY) same
  · rfl
  · exact (distinct y fromY same.symm).elim
  · exact (distinct x fromX same).elim
  · exact path_selects_one_source_per_bucket path x y fromX fromY same

set_option maxHeartbeats 3500000 in
/-- The region closure required by the ordinary recursive failure
trace. The invisible-arrow and spouse cases share the same proof
after transfer to one selected standard MAG. -/
theorem original_PAG_regions_have_no_invisible_incoming
    [DecidableEq V] [Fintype V]
    (refValid : BaseMAG reference) (finite : Enumerated V)
    (membership : BucketMarks reference bucket)
    (simplicial : TwoSimplicialVertices bucket (possibleParent reference))
    (incoming : UniformIncoming bucket (possibleParent reference))
    (spouses : UniformOutsideSpouses bucket (headSaturated reference))
    (uniform : UniformPcHead reference bucket)
    (rank : Bucket → Nat)
    (ptOrder : ∀ p x, possibleParent reference p x →
      bucket p ≠ bucket x → rank (bucket p) < rank (bucket x)) :
    RegionHasNoInvisibleIncoming reference bucket := by
  classical
  intro current seed whole sub p inP outside y inRegion enters
  obtain ⟨inY,s,inSeed,t,inT,sameTarget,related⟩ := mem_region.mp inRegion
  have inS : s ∈ current := sub inSeed
  have bucketCross : bucket p ≠ bucket y :=
    fun same => outside (region_keeps_whole_buckets whole y p inRegion same.symm)
  have movedToT := uniform p y t false bucketCross sameTarget.symm enters
  have crossT : bucket p ≠ bucket t := fun same => bucketCross (same.trans sameTarget)
  have conclude (pc : PcRelated reference (· ∈ current) s p) : False :=
    outside (mem_region.mpr ⟨inP,s,inSeed,p,inP,rfl,pc⟩)
  by_cases sameSeed : bucket s = bucket t
  · have adjS := uniform p t s false crossT sameSeed.symm movedToT
    have apart : s ≠ p := fun equal => crossT ((congrArg bucket equal).symm.trans sameSeed)
    exact conclude ⟨inS,inP,.inr ⟨[],.single apart
      (PcIncidence.reverse ⟨adjS.1,adjS.2.1,adjS.2.2.1,nofun,nofun⟩)⟩⟩
  obtain ⟨_,_,same | ⟨_,path⟩⟩ := related
  · exact (sameSeed (congrArg bucket same)).elim
  obtain ⟨middle,shortened⟩ := pc_path_has_distinct_bucket_representatives membership uniform path sameSeed
  let selected (v : V) := v = p ∨ v ∈ pathVertices s t middle
  have permitted : OneSourcePerBucket bucket selected :=
    add_region_outside_to_path_selection shortened inSeed inS inT whole outside
  obtain ⟨graph, standard, orientation⟩ := standard_orientations_of_bucket_marks refValid
    (LEGSeedFromPAG.valid_circle_completion refValid finite) membership simplicial rank ptOrder incoming
    selected permitted
  obtain ⟨circles,valid,equiv,parents⟩ := standard
  let mag := completeWith reference circles
  have orientMag : BucketOrientation bucket (possibleParent reference) mag.directed selected := by
    rw [← show graph.parent = mag.directed from funext fun p => funext fun x => propext (parents p x)]
    exact orientation
  have selectedS : selected s := .inr (by simp [pathVertices])
  have selectedT : selected t := .inr (by simp [pathVertices])
  have transfers (u v : V) (a b : Bool) (su : selected u) (sv : selected v)
      (edge : PcIncidence reference u a v b) : ActualPcIncidence mag u a v b :=
    selected_pc_incidence refValid membership spouses valid equiv orientMag su sv edge
  have actual := transfer_selected_path shortened transfers (fun _ _ kept => kept)
    (fun _ onPath => Or.inr onPath)
  obtain ⟨root,insideRoot,seedLink,targetLink⟩ := actual_pc_path_has_two_links actual inS inT
  have pLink : LinksToDistrict mag (· ∈ current) p t := by
    rcases transfers p t false true (.inl rfl) selectedT movedToT with pair | ⟨_,unseen⟩ | ⟨bad,_⟩
    · exact .inl (.tail (.refl _) ⟨inP,inT,pair⟩)
    · exact .inr ⟨t,inT,unseen,.refl _⟩
    · cases bad
  have separated : s ≠ p := by
    intro equal
    subst s
    exact outside (selected_vertices_of_path_lie_in_region shortened inSeed inS inT _ (by simp [pathVertices]))
  obtain ⟨_,_,_,pc⟩ := two_links_give_actual_pc_path separated insideRoot seedLink
    (links_to_district_transitive valid pLink targetLink)
  have invariantSpouses (x z : V) (pair : Spouses mag x z) :
      InvariantHead reference x z ∧ InvariantHead reference z x := by
    have both := complete_spouses_are_invariant pair
    exact ⟨fun alternative proper equivalence => .inr (both alternative proper equivalence),
      fun alternative proper equivalence => .inr ((both alternative proper equivalence).elim Or.inr Or.inl)⟩
  exact conclude (loyal_MAG_invisible_collider_path_transfers_to_original_pc refValid valid equiv
    membership uniform invariantSpouses inS inP separated pc)

#print axioms original_PAG_regions_have_no_invisible_incoming

end CtfLean.PAGOrdinaryRegionBoundary
