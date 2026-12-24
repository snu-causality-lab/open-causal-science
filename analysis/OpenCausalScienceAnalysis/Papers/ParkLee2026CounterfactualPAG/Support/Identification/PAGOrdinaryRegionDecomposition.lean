import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGPrincipalIrreducibleRegions

/-! The common region quotient in Algorithm 1, line 10, and
strict decrease of each of its three target sets. -/

namespace CtfLean.PAGOrdinaryRegionDecomposition

open BowDownward LatentProjection MSeparation LEGResponseRepresentation
open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open PAGOrdinaryIDPFailureTrace PAGOrdinaryBoundaryRemoval PAGOrdinaryKernelCombination
open PAGPrincipalIrreducibleRegions

open private pc_symmetric from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGPrincipalIrreducibleRegions

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}

theorem region_contains_seeds {scope seed : Finset V} (seedSubset : seed ⊆ scope) :
    seed ⊆ region reference bucket scope seed := by
  intro x xSeed
  have there := seedSubset xSeed
  exact mem_region.mpr ⟨there,x,xSeed,x,there,rfl,there,there,.inl rfl⟩

variable [DecidableEq V] [DecidableEq Bucket]

/-- Whenever the left region is proper, each of lines 9–10's
three recursive subtargets is strictly smaller. The other region
excludes the chosen seed bucket by symmetry of the pc relation. -/
theorem proper_first_region_gives_strict_subtargets
    {current child : Finset V} {v : V} (inside : v ∈ current)
    (leftProper : region reference bucket current (bucketIn current bucket v) ⊂ current)
    (subcall : child ∈ subtargets reference bucket current v) :
    child ⊂ current := by
  let left := region reference bucket current (bucketIn current bucket v)
  let right := region reference bucket current (current \ left)
  have vCannotEnter : v ∉ right := by
    intro entered
    obtain ⟨_,s,sApart,t,tIn,nearV,related⟩ := mem_region.mp entered
    have outside := (Finset.mem_sdiff.mp sApart).2
    have stays := (Finset.mem_sdiff.mp sApart).1
    have tInBucket : t ∈ bucketIn current bucket v := Finset.mem_filter.mpr ⟨tIn,nearV⟩
    exact outside (mem_region.mpr ⟨stays,t,tInBucket,s,stays,rfl,pc_symmetric related⟩)
  have rightProper : right ⊂ current := Finset.ssubset_iff_subset_ne.mpr
    ⟨region_is_subset _ _,fun same => vCannotEnter (same.symm ▸ inside)⟩
  change child ∈ [left,right,left ∩ right] at subcall
  simp only [List.mem_cons,List.not_mem_nil,or_false] at subcall
  rcases subcall with rfl | rfl | rfl
  · exact leftProper
  · exact rightProper
  · exact lt_of_le_of_lt (fun _ present => (Finset.mem_inter.mp present).1) leftProper

omit [DecidableEq Bucket] in
/-- A single numerical quotient recovers the current kernel from the
three region kernels, in every compatible finite causal model. -/
theorem region_quotient_is_current_kernel
    {actual mag : Diagram V} (refMAG : BaseMAG reference) (finite : Enumerated V)
    (targetMAG : BaseMAG mag) (equiv : MarkovEquivalent reference mag) (adm : CompatibleWith mag actual)
    (membership : PAGStandardAugmentation.BucketMarks reference bucket)
    (regions : RegionHasNoInvisibleIncoming reference bucket)
    {current seed : Finset V} (whole : IsWhole bucket current) (seedSubset : seed ⊆ current)
    {Value : V → Type} {State : Type} {graph : WorldTerms.Graph V}
    (model : LocalModel Value State graph) (law : FiniteLaw State ℝ)
    (compatible : ∀ A B, Nonadjacent (Spouses actual) A B →
      Independent (mass law) (model.stateBlock A) (model.stateBlock B))
    (row : Valuation Value) (positive : 0 < observedMass model.toModel law row) :
    let L := region reference bucket current seed
    let R := region reference bucket current (current \ L)
    let Q := fun C : Finset V => kernelMass model.toModel law (· ∈ C) row
    Q current = Q L * Q R / Q (L ∩ R) := by
  dsimp only
  let L := region reference bucket current seed
  let R := region reference bucket current (current \ L)
  have top : Downset reference (· ∈ current) (· ∈ current) :=
    ⟨fun _ => id,fun _ _ route _ => route.1⟩
  have left : Downset reference (· ∈ current) (· ∈ L) :=
    region_in_downset_is_downset membership regions top whole seedSubset
  have right : Downset reference (· ∈ current) (· ∈ R) :=
    region_in_downset_is_downset membership regions top whole Finset.sdiff_subset
  have covers : (fun x => x ∈ L ∨ x ∈ R) = (· ∈ current) := by
    funext x
    apply propext
    classical
    refine ⟨fun h => h.elim (left.1 x) (right.1 x),?_⟩
    intro present
    by_cases inL : x ∈ L
    · exact .inl inL
    · exact .inr (region_contains_seeds Finset.sdiff_subset (Finset.mem_sdiff.mpr ⟨present,inL⟩))
  have meets : (fun x => x ∈ L ∧ x ∈ R) = (· ∈ L ∩ R) := by
    funext x
    exact propext Finset.mem_inter.symm
  have identity := kernelMass_downsets_union_intersection refMAG finite targetMAG equiv adm left right
    model law compatible row
  rw [covers,meets] at identity
  exact (eq_div_iff (ne_of_gt (positive_kernel_of_positive_observation model.toModel law
    (· ∈ L ∩ R) row positive))).mpr identity

#print axioms proper_first_region_gives_strict_subtargets
#print axioms region_quotient_is_current_kernel

end CtfLean.PAGOrdinaryRegionDecomposition
