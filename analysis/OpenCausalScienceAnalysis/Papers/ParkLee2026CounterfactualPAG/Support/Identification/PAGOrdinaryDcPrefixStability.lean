import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryDcGroupPrefixes
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryPrefixRatioFactorization

/-! The two prefix contributions outside the chosen district group
are invariant when the deleted bucket's row is replaced. -/

namespace CtfLean.PAGOrdinaryDcPrefixStability

open BowDownward LatentProjection MSeparation MaximalProjectionCompletion LEGResponseRepresentation
open AridInducingPaths FiniteExogenous KernelSemantics KernelFactorization WorldTerms
open PAGRootedCompletion PAGParallelBucketPcPaths PAGParallelPrefixMarginals PAGParallelContextRatios
open PAGOrdinaryActualBucketRemoval PAGOrdinaryIDPFailureTrace PAGOrdinaryTouchingDistrictRemoval
open PAGOrdinaryDcGroupPrefixes PAGOrdinaryPrefixRatioFactorization PAGStandardAugmentation

open private heading_excludes_visible_reverse from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPcBucketTransfer

variable {V Bucket : Type} {reference actual : Diagram V} {bucket : V → Bucket}
variable [DecidableEq V] [DecidableEq Bucket]
variable {Value : V → Type} {State : Type} {graph : WorldTerms.Graph V}

noncomputable def dcGroupIndices (reference : Diagram V) (bucket : V → Bucket)
    (current : Finset V) (pivot : V) (rank : Bucket → Nat) (count : Nat) : Finset Nat :=
  @Finset.filter Nat
    (fun i => ∃ x ∈ current, rank (bucket x) = i ∧ DcGroup reference current (bucketIn current bucket pivot) x)
    (fun _ => Classical.propDecidable _) (Finset.range count)

omit [DecidableEq V] in
theorem mem_dcGroupIndices {current : Finset V} {pivot : V} {rank : Bucket → Nat} {count i : Nat} :
    i ∈ dcGroupIndices reference bucket current pivot rank count ↔
      i < count ∧ ∃ x ∈ current, rank (bucket x) = i ∧
        DcGroup reference current (bucketIn current bucket pivot) x :=
  by
    unfold dcGroupIndices
    simpa only [Finset.mem_range] using
      (@Finset.mem_filter Nat (fun j => ∃ x ∈ current, rank (bucket x) = j ∧
        DcGroup reference current (bucketIn current bucket pivot) x)
        (fun _ => Classical.propDecidable _) (Finset.range count) i)

omit [DecidableEq V] [DecidableEq Bucket] in
theorem dc_edge_iff_invariant_bidirected {current : Finset V} {p x : V}
    (refMAG : BaseMAG reference) :
    DcEdge reference (· ∈ current) p x ↔
      p ∈ current ∧ x ∈ current ∧ GraphAdj reference p x ∧
        LoyalMAGCompletion.InvariantHead reference p x ∧ LoyalMAGCompletion.InvariantHead reference x p := by
  constructor
  · rintro ⟨inP,inX,edge⟩
    exact ⟨inP,inX,edge.1,edge.2.2.2.2 rfl,edge.2.2.2.1 rfl⟩
  · rintro ⟨inP,inX,adj,headAtX,headAtP⟩
    exact ⟨inP,inX,adj,heading_excludes_visible_reverse refMAG headAtP,
      heading_excludes_visible_reverse refMAG headAtX,fun _ => headAtP,fun _ => headAtX⟩

noncomputable def prefixKernelRatio (model : Model Value State graph) (law : FiniteLaw State ℝ)
    (scope : Finset V) (index : V → Nat) (i : Nat) (row : Valuation Value) : ℝ :=
  kernelMass model law (· ∈ orderedPrefix scope index (i + 1)) row /
    kernelMass model law (· ∈ orderedPrefix scope index i) row

omit [DecidableEq V] [DecidableEq Bucket] in
private theorem reverse_spouses {scope : V → Prop} {x y : V}
    (walk : Ancestor (WithinSpouse actual scope) x y) : Ancestor (WithinSpouse actual scope) y x := by
  induction walk with
  | refl => exact .refl _
  | tail _ edge ih =>
    exact ancestor_trans (.tail (.refl _) ⟨edge.2.1,edge.1,edge.2.2.elim Or.inr Or.inl⟩) ih

set_option maxHeartbeats 3600000 in
theorem complementary_prefix_ratio_factors_are_invariant_on_removed_bucket
    {mag : Diagram V} (refMAG : BaseMAG reference) (finite : Enumerated V) (targetMAG : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag) (adm : CompatibleWith mag actual)
    (membership : BucketMarks reference bucket) (uniform : UniformPcHead reference bucket)
    (parents : ∀ p x, graph.parent p x ↔ actual.directed p x)
    (model : LocalModel Value State graph) (law : FiniteLaw State ℝ)
    (compatible : ∀ X Y, Nonadjacent (Spouses actual) X Y →
      Independent (mass law) (model.stateBlock X) (model.stateBlock Y))
    (current : Finset V) (pivot : V)
    (eligible : Eligible reference current (bucketIn current bucket pivot))
    (rank : Bucket → Nat) (distinct : Function.Injective rank)
    (ptOrder : ∀ p x, possibleParent reference p x →
      bucket p ≠ bucket x → rank (bucket p) < rank (bucket x))
    (count : Nat) (row other : Valuation Value)
    (sameOff : ∀ x, x ∉ bucketIn current bucket pivot → row x = other x)
    (positive : ∀ v, 0 < observedMass model.toModel law v) :
    let B := bucketIn current bucket pivot
    let D := touchingDistricts actual current B
    let R := current \ D
    let C := dcGroupIndices reference bucket current pivot rank count
    let ratio := fun S i => prefixKernelRatio model.toModel law S (rank ∘ bucket) i
    (∀ i ∈ C, ratio R i row = ratio R i other) ∧
      (∀ i ∈ Finset.range count \ C, ratio D i row = ratio D i other) := by
  classical
  dsimp only
  let B := bucketIn current bucket pivot
  let D := touchingDistricts actual current B
  let R := current \ D
  let C := dcGroupIndices reference bucket current pivot rank count
  let ix := rank ∘ bucket
  let P := fun i => orderedPrefix current ix i
  have Dsubset : D ⊆ current := fun _ h => (mem_touchingDistricts.mp h).1
  have Rsubset : R ⊆ current := Finset.sdiff_subset
  have Bsubset : B ⊆ D := by
    intro x inB
    have inCurrent := (Finset.mem_filter.mp inB).1
    exact mem_touchingDistricts.mpr ⟨inCurrent,x,inCurrent,
      fun kept => (Finset.mem_sdiff.mp kept).2 inB,.refl _⟩
  have nextSubset (S : Finset V) (i : Nat) : orderedPrefix S ix i ⊆ orderedPrefix S ix (i+1) :=
    fun _ here => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp here).1,Nat.lt_succ_of_lt (Finset.mem_filter.mp here).2⟩
  have embedPrefix {S : Finset V} (sub : S ⊆ current) (i : Nat) : orderedPrefix S ix i ⊆ P i :=
    fun _ here => Finset.mem_filter.mpr ⟨sub (Finset.mem_filter.mp here).1,(Finset.mem_filter.mp here).2⟩
  have newly {S : Finset V} {z : V} {i : Nat} (inZ : z ∈ orderedPrefix S ix (i+1))
      (outZ : z ∉ orderedPrefix S ix i) : rank (bucket z) = i := by
    have upper : ix z < i+1 := (Finset.mem_filter.mp inZ).2
    have lower : ¬ ix z < i := fun near =>
      outZ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp inZ).1,near⟩)
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp upper) (Nat.le_of_not_lt lower)
  have latest {z : V} {i : Nat} (atZ : rank (bucket z) = i) (x : V) (held : x ∈ P (i+1)) :
      rank (bucket x) ≤ rank (bucket z) := by
    rw [atZ]
    exact Nat.lt_succ_iff.mp (Finset.mem_filter.mp held).2
  have intoCurrent {i : Nat} : P i ⊆ current := Finset.filter_subset _ _
  have liftPath {S : Finset V} (sub : S ⊆ current) {i : Nat} {x y : V}
      (path : Ancestor (WithinSpouse actual (· ∈ orderedPrefix S ix i)) x y) :
      Ancestor (WithinSpouse actual (· ∈ P i)) x y :=
    LEGMarkSelection.ancestor_mono (fun ⦃_ _⦄ h => ⟨embedPrefix sub i h.1, embedPrefix sub i h.2.1,h.2.2⟩) path
  have RnotB (x : V) (kept : x ∈ R) : x ∉ B :=
    fun inB => (Finset.mem_sdiff.mp kept).2 (Bsubset inB)
  have Doutputs (i : Nat) (notGrouped : i ∈ Finset.range count \ C)
      (x : V) (touched : touches actual (orderedPrefix D ix (i+1)) (orderedPrefix D ix i) x) : x ∉ B := by
    intro inB
    obtain ⟨inX,z,inZ,outZ,path⟩ := touched
    have atZ := newly inZ outZ
    have groupZ := prefix_district_meeting_removed_bucket_has_latest_vertex_in_dc_group
      refMAG finite targetMAG equiv adm membership uniform (intoCurrent (i := i+1)) pivot eligible
      (embedPrefix Dsubset _ inZ) (embedPrefix Dsubset _ inX) inB (liftPath Dsubset (reverse_spouses path))
      rank ptOrder (latest atZ)
    obtain ⟨inRange,no⟩ := Finset.mem_sdiff.mp notGrouped
    exact no (mem_dcGroupIndices.mpr ⟨Finset.mem_range.mp inRange,z,groupZ.1,atZ,groupZ⟩)
  constructor
  · intro i grouped
    apply prefix_ratio_invariant_of_untouched_rows actual model law compatible (nextSubset R i) ?_ ?_ row other sameOff positive
    · intro x touched
      exact RnotB x (Finset.mem_filter.mp touched.1).1
    · intro source removed w touched arrow
      obtain ⟨inW,z,inZ,outZ,path⟩ := touched
      obtain ⟨_,node,_,rNode,groupNode⟩ := mem_dcGroupIndices.mp grouped
      have atZ := newly inZ outZ
      have groupZ := dc_group_retains_whole_buckets membership uniform groupNode
        (Rsubset (Finset.mem_filter.mp inZ).1) (distinct (rNode.trans atZ.symm))
      exact no_removed_parent_of_dc_group_touched_prefix_district refMAG finite targetMAG equiv adm
        membership uniform (intoCurrent (i := i+1)) pivot eligible removed
        (RnotB w (Finset.mem_filter.mp inW).1) (RnotB z (Finset.mem_filter.mp inZ).1)
        (embedPrefix Rsubset _ inW) (embedPrefix Rsubset _ inZ) groupZ (liftPath Rsubset (reverse_spouses path))
        rank ptOrder (latest atZ) ((parents source w).mp arrow)
  · intro i notGrouped
    apply prefix_ratio_invariant_of_untouched_rows actual model law compatible (nextSubset D i)
      (Doutputs i notGrouped) ?_ row other sameOff positive
    intro source removed w touched arrow
    exact eligible_bucket_has_no_child_in_touching_districts refMAG finite targetMAG equiv adm
      membership uniform pivot eligible removed (Doutputs i notGrouped w touched)
      (mem_touchingDistricts.mp (Finset.mem_filter.mp touched.1).1) ((parents source w).mp arrow)

#print axioms dc_edge_iff_invariant_bidirected
#print axioms complementary_prefix_ratio_factors_are_invariant_on_removed_bucket

end CtfLean.PAGOrdinaryDcPrefixStability
