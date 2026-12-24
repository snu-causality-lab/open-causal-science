import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGPrecedenceComponents
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryRegionBoundary

/-! The exact region-irreducibility test on a nonempty downset is
equivalent to being a principal ideal of the actual precedence order. -/

namespace CtfLean.PAGPrincipalIrreducibleRegions

open BowDownward LatentProjection LoyalMAGCompletion
open PAGRootedCompletion PAGStandardAugmentation PAGVisibleColliderTransfer
open PAGParallelAncestry PAGParallelPrefixPc PAGParallelBucketPcPaths
open PAGParallelPrefixCoverPaths PAGParallelOrientedRows
open PAGOrdinaryKernelCombination PAGPrincipalIdealWeights PAGPrecedenceComponents
open PAGOrdinaryBoundaryRemoval PAGOrdinaryIDPFailureTrace

open private shorten_walk from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPrefixCoverPaths

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}

private theorem reverse_graph_adj {p x : V} (edge : GraphAdj reference p x) : GraphAdj reference x p :=
  edge.elim (fun h => .inr (.inl h))
    (fun h => h.elim Or.inl (fun spouse => .inr (.inr (spouse.elim Or.inr Or.inl))))

private theorem reach_within_bucket_is_precedence
    (membership : BucketMarks reference bucket)
    (connected : BucketConnected bucket (possibleParent reference))
    {D : Finset V} (whole : IsWhole bucket D) {s t : V} (sIn : s ∈ D) (same : bucket s = bucket t) :
    ReachWithin (PrecedenceArc reference) (· ∈ D) s t := by
  have original := connected s t same
  have convert {x y : V} (same : bucket x = bucket y) (edge : possibleParent reference x y) :
      PrecedenceArc reference x y := by
    have circle := (membership x y edge.1).mp same
    exact ⟨⟨edge.1,internal_possible_parent_is_invisible membership x y same edge,
      internal_possible_parent_is_invisible membership y x same.symm ⟨reverse_graph_adj edge.1,circle.1⟩,
      nofun,nofun⟩,.inr circle⟩
  have lift {x : V}
      (path : IntrinsicSinks.Walk (fun p q => possibleParent reference p q ∧ bucket q = bucket s) s x) :
      ReachWithin (PrecedenceArc reference) (· ∈ D) s x ∧ bucket x = bucket s := by
    induction path with
    | refl => exact ⟨.refl sIn,rfl⟩
    | @tail before finish _ edge ih =>
      exact ⟨ih.1.tail (convert (ih.2.trans edge.2.symm) edge.1) (whole s finish sIn edge.2.symm),edge.2⟩
  exact (lift original.2).1

private theorem pc_symmetric {inside : V → Prop} {s t : V} (edge : PcRelated reference inside s t) :
    PcRelated reference inside t s := by
  classical
  have reversePath {x y : V} {a b : Bool} {middle : List V}
      (path : PcPath reference inside x a y b middle) : PcWalk reference inside x a y b middle := by
    induction path with
    | single _ edge => exact .single edge
    | prepend _ _ _ edge held _ ih => exact .prepend edge held ih
  obtain ⟨hs,ht,same | ⟨_,route⟩⟩ := edge
  · exact ⟨ht,hs,.inl same.symm⟩
  by_cases same : s = t
  · exact ⟨ht,hs,.inl same.symm⟩
  exact ⟨ht,hs,.inr (shorten_walk (reversePath route).reverse (Ne.symm same))⟩

theorem region_in_downset_is_downset (membership : BucketMarks reference bucket)
    (regions : RegionHasNoInvisibleIncoming reference bucket)
    {D C A : Finset V} (down : Downset reference (· ∈ D) (· ∈ C))
    (whole : IsWhole bucket C) (seed : A ⊆ C) :
    Downset reference (· ∈ D) (· ∈ region reference bucket C A) := by
  have subsets := region_is_subset (reference := reference) (bucket := bucket) C A
  have stayWhole := region_keeps_whole_buckets (reference := reference) (seed := A) whole
  have noInvisible := regions C A whole seed
  refine ⟨fun _ stays => down.1 _ (subsets stays), ?_⟩
  intro p x path inX
  obtain ⟨pD,steps⟩ := path
  induction steps with
  | refl => exact inX
  | @tail prev next prior edge ih =>
    have inPrev : prev ∈ D := (show ReachWithin (PrecedenceArc reference) (· ∈ D) p prev from ⟨pD,prior⟩).target
    have prevC : prev ∈ C := down.2 prev next ((ReachWithin.refl inPrev).tail edge.1 edge.2) (subsets inX)
    apply ih
    rcases edge.1.2 with arrowHead | circles
    · exact Classical.byContradiction (fun outside => noInvisible prev prevC outside next inX
        ⟨edge.1.1.1,edge.1.1.2.1,edge.1.1.2.2.1,nofun,fun _ => arrowHead⟩)
    · exact stayWhole next prev inX ((membership prev next edge.1.1.1).mpr circles).symm

variable [Finite V] [DecidableEq Bucket]

set_option maxHeartbeats 2600000 in
/-- The no-decomposition condition in Algorithm 1, line 9,
has the principal-ideal characterization in the manuscript. -/
theorem region_irreducible_iff_principal_ideal (membership : BucketMarks reference bucket)
    (connected : BucketConnected bucket (possibleParent reference))
    (regions : RegionHasNoInvisibleIncoming reference bucket)
    {D C : Finset V} (ambientWhole : IsWhole bucket D) (whole : IsWhole bucket C)
    (down : Downset reference (· ∈ D) (· ∈ C)) (occupied : C.Nonempty) :
    (∀ v ∈ C, region reference bucket C (bucketIn C bucket v) = C) ↔
      ∃ q : Component reference (· ∈ D),
        ∀ v, v ∈ C ↔ vertices reference (· ∈ D) (principal q) v := by
  classical
  let lift (x : {v // v ∈ C}) := component reference (· ∈ D) ⟨x.val,down.1 x.val x.property⟩
  constructor
  · intro irreducible
    have inhabited : (Finset.univ : Finset {v // v ∈ C}).Nonempty :=
      ⟨⟨occupied.choose,occupied.choose_spec⟩,Finset.mem_univ _⟩
    obtain ⟨v,maxV⟩ := Finset.exists_maximalFor lift Finset.univ inhabited
    refine ⟨lift v,fun x => ⟨?_,?_⟩⟩
    · intro inX
      have inRegion : x ∈ region reference bucket C (bucketIn C bucket v.val) :=
        (irreducible v.val v.property).symm ▸ inX
      obtain ⟨_,s,seed,t,inT,sameTX,pc⟩ := mem_region.mp inRegion
      obtain ⟨u,inU,sToU,tToU⟩ := pc_related_have_common_upper pc
      have addr (x : V) (ok : x ∈ C) : x ∈ D := down.1 x ok
      have fromSeed := Finset.mem_filter.mp seed
      have vToS := reach_within_bucket_is_precedence membership connected ambientWhole
        (addr v.val v.property) fromSeed.2.symm
      have xToT := reach_within_bucket_is_precedence membership connected ambientWhole
        (addr x inX) sameTX.symm
      have vLeU : lift v ≤ lift ⟨u,inU⟩ := (component_order_exact _ _ _ _).mpr
        (vToS.trans (sToU.weaken addr))
      have xLeU : lift ⟨x,inX⟩ ≤ lift ⟨u,inU⟩ := (component_order_exact _ _ _ _).mpr
        (xToT.trans (tToU.weaken addr))
      exact ⟨addr x inX,mem_principal.mpr (xLeU.trans (maxV.2 (Finset.mem_univ _) vLeU))⟩
    · rintro ⟨inD,order⟩
      exact down.2 x v.val ((component_order_exact _ _ _ _).mp (mem_principal.mp order)) v.property
  · rintro ⟨q,ideal⟩
    induction q using Quotient.inductionOn with
    | _ rep =>
      have inC : rep.val ∈ C := (ideal _).mpr ⟨rep.property,mem_principal.mpr le_rfl⟩
      have certify (v : V)
          (containsRep : rep.val ∈ region reference bucket C (bucketIn C bucket v)) :
          region reference bucket C (bucketIn C bucket v) = C := by
        apply Finset.Subset.antisymm (region_is_subset _ _)
        have regionDown := region_in_downset_is_downset membership regions down whole
          (seed := Finset.filter_subset (fun x => bucket x = bucket v) C)
        intro x inX
        obtain ⟨inD,order⟩ := (ideal x).mp inX
        exact regionDown.2 x rep.val ((component_order_exact _ _ _ _).mp (mem_principal.mp order)) containsRep
      have fullAtRep := certify rep.val
        (mem_region.mpr ⟨inC,rep.val,Finset.mem_filter.mpr ⟨inC,rfl⟩,
          rep.val,inC,rfl,inC,inC,.inl rfl⟩)
      intro v inV
      apply certify v
      have relatedToRep : v ∈ region reference bucket C (bucketIn C bucket rep.val) := fullAtRep.symm ▸ inV
      obtain ⟨_,s,atRep,t,inT,nearV,pc⟩ := mem_region.mp relatedToRep
      obtain ⟨inS,nearRep⟩ := Finset.mem_filter.mp atRep
      exact mem_region.mpr ⟨inC,t,Finset.mem_filter.mpr ⟨inT,nearV⟩,s,inS,nearRep,pc_symmetric pc⟩

#print axioms region_in_downset_is_downset
#print axioms region_irreducible_iff_principal_ideal

end CtfLean.PAGPrincipalIrreducibleRegions
