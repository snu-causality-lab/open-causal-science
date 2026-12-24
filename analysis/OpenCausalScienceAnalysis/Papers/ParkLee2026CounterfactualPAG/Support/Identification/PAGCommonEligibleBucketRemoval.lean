import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryDcPrefixStability
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGCommonBucketRemovalReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Proposition 2's common numerical removal formula, with the
dc-component group computed in the original induced PAG. -/

namespace CtfLean.PAGCommonEligibleBucketRemoval

open BowDownward LatentProjection MSeparation LEGResponseRepresentation FiniteExogenous
open WorldTerms KernelSemantics KernelFactorization PAGAncestralMarginal PAGKernelNormalization
open PAGRootedCompletion PAGParallelPrefixPc PAGParallelBucketPcPaths PAGParallelPrefixMarginals
open PAGParallelContextRatios PAGStandardAugmentation
open PAGOrdinaryActualBucketRemoval PAGOrdinaryIDPFailureTrace PAGOrdinaryTouchingDistrictRemoval
open PAGOrdinaryDcPrefixStability PAGOrdinaryPrefixRatioFactorization PAGCommonBucketRemovalReduction
open scoped BigOperators

open private untouched_separated from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelContextRatios

variable {V Bucket : Type} {reference actual : Diagram V} {bucket : V → Bucket}
variable [DecidableEq V] [DecidableEq Bucket]
variable {Value : V → Type} [∀ v, Fintype (Value v)] {State : Type} {graph : WorldTerms.Graph V}

/-- The numerator uses only the original-PAG dc group and successive
bucket-prefix ratios from one supplied ordinary kernel. -/
noncomputable def dcPrefixNumerator (reference : Diagram V) (bucket : V → Bucket)
    (current : Finset V) (pivot : V) (rank : Bucket → Nat) (count : Nat)
    (supplied : Valuation Value → ℝ) (row : Valuation Value) : ℝ :=
  ∏ i ∈ dcGroupIndices reference bucket current pivot rank count,
    prefixRatioFromOneKernel current (rank ∘ bucket) supplied i row

set_option maxHeartbeats 6500000 in
theorem common_dc_prefix_bucket_removal_is_actual_kernel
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
    (count : Nat) (covers : ∀ x ∈ current, rank (bucket x) < count)
    (positive : ∀ v, 0 < observedMass model.toModel law v)
    (supplied : Valuation Value → ℝ)
    (oneKernel : supplied = kernelMass model.toModel law (· ∈ current))
    (row : Valuation Value) :
    let B := bucketIn current bucket pivot
    let G := dcPrefixNumerator reference bucket current pivot rank count supplied
    kernelMass model.toModel law (· ∈ current \ B) row =
      supplied row / G row * marginalOver B G row := by
  classical
  subst supplied
  dsimp only
  let B := bucketIn current bucket pivot
  let D := touchingDistricts actual current B
  let R := current \ D
  let C := dcGroupIndices reference bucket current pivot rank count
  let ix := rank ∘ bucket
  let Q := fun S : Finset V => kernelMass model.toModel law (· ∈ S)
  let ratio := fun S i => prefixKernelRatio model.toModel law S ix i
  let G := dcPrefixNumerator reference bucket current pivot rank count (Q current)
  have Dsubset : D ⊆ current := fun _ h => (mem_touchingDistricts.mp h).1
  have Csubset : C ⊆ Finset.range count :=
    fun _ h => Finset.mem_range.mpr (mem_dcGroupIndices.mp h).1
  have ordering (p x : V) (_ : p ∈ current) (_ : x ∈ current) (directed : actual.directed p x) :
      ix p ≤ ix x := by
    by_cases same : bucket p = bucket x
    · exact le_of_eq (congrArg rank same)
    · exact le_of_lt (ptOrder p x (actual_parent_is_possible refMAG targetMAG equiv adm directed) same)
  have ratioFrom (i : Nat) (v : Valuation Value) :
      prefixRatioFromOneKernel current ix (Q current) i v = ratio current i v :=
    (prefix_ratio_correct_with_positive_denominator actual parents current ix ordering
      model.toModel law positive (Q current) rfl i v).1
  have together : Nonadjacent (Spouses actual) (· ∈ D) (· ∈ R) := by
    have d : (· ∈ D) = touches actual current (current \ B) :=
      funext fun _ => propext mem_touchingDistricts
    have r : (· ∈ R) = fun x => x ∈ current ∧ ¬ touches actual current (current \ B) x := by
      funext x
      exact propext (Finset.mem_sdiff.trans (and_congr_right fun _ => not_congr mem_touchingDistricts))
    rw [d,r]
    exact untouched_separated actual current (current \ B)
  have splitAt (j : Nat) (v : Valuation Value) :
      Q (orderedPrefix current ix j) v =
        Q (orderedPrefix D ix j) v * Q (orderedPrefix R ix j) v := by
    have union : (· ∈ orderedPrefix current ix j) =
        fun x => x ∈ orderedPrefix D ix j ∨ x ∈ orderedPrefix R ix j := by
      funext x
      apply propext
      simp only [orderedPrefix,Finset.mem_filter]
      constructor
      · rintro ⟨inCurrent,small⟩
        by_cases inD : x ∈ D
        · exact .inl ⟨inD,small⟩
        · exact .inr ⟨Finset.mem_sdiff.mpr ⟨inCurrent,inD⟩,small⟩
      · rintro (⟨inD,small⟩ | ⟨inR,small⟩)
        · exact ⟨Dsubset inD,small⟩
        · exact ⟨(Finset.mem_sdiff.mp inR).1,small⟩
    unfold Q
    rw [union]
    exact kernelMass_split model law _ _ v (compatible _ _
      ⟨fun x left right => together.1 x (Finset.mem_filter.mp left).1 (Finset.mem_filter.mp right).1,
        fun x y left right => together.2 x y (Finset.mem_filter.mp left).1 (Finset.mem_filter.mp right).1⟩)
  have qPositive (S : Finset V) (v : Valuation Value) : 0 < Q S v :=
    positive_kernel_of_positive_observation model.toModel law (· ∈ S) v (positive v)
  have rPositive (S : Finset V) (i : Nat) (v : Valuation Value) : 0 < ratio S i v :=
    div_pos (qPositive _ _) (qPositive _ _)
  have ratioSplit (i : Nat) (v : Valuation Value) :
      ratio current i v = ratio D i v * ratio R i v := by
    change Q (orderedPrefix current ix (i+1)) v / Q (orderedPrefix current ix i) v =
      (Q (orderedPrefix D ix (i+1)) v / Q (orderedPrefix D ix i) v) *
      (Q (orderedPrefix R ix (i+1)) v / Q (orderedPrefix R ix i) v)
    rw [splitAt,splitAt]
    field_simp [ne_of_gt (qPositive (orderedPrefix D ix i) v),
      ne_of_gt (qPositive (orderedPrefix R ix i) v)]
  have factorG (v : Valuation Value) :
      G v = ∏ i ∈ C, ratio D i v * ratio R i v := by
    unfold G dcPrefixNumerator
    apply Finset.prod_congr rfl
    intro i _
    exact (ratioFrom i v).trans (ratioSplit i v)
  have bottomScope : (· ∈ orderedPrefix D ix 0) = unionOf [] := by
    funext x
    simp [orderedPrefix,unionOf]
  have zero (v : Valuation Value) : Q (orderedPrefix D ix 0) v = 1 := by
    unfold Q
    rw [bottomScope,kernelMass_factorization model law (Spouses actual) compatible [] .nil v]
    rfl
  have endpoint : orderedPrefix D ix count = D := by
    ext x
    rw [orderedPrefix,Finset.mem_filter]
    exact ⟨And.left,fun inD => ⟨inD,covers x (Dsubset inD)⟩⟩
  have totalD (v : Valuation Value) :
      (∏ i ∈ Finset.range count, ratio D i v) = Q D v := by
    change (∏ i ∈ Finset.range count,
      Q (orderedPrefix D ix (i+1)) v / Q (orderedPrefix D ix i) v) = Q D v
    have telescope := prefix_ratio_product (fun i => Q (orderedPrefix D ix i) v)
      (fun i => qPositive _ _) count
    rw [endpoint,zero,div_one] at telescope
    exact telescope
  have GPositive (v : Valuation Value) : 0 < G v := by
    rw [factorG]
    exact Finset.prod_pos (fun i _ => mul_pos (rPositive _ _ _) (rPositive _ _ _))
  have residual (v : Valuation Value) :
      G v / Q D v = (∏ i ∈ C, ratio R i v) / (∏ i ∈ Finset.range count \ C, ratio D i v) := by
    rw [factorG,← totalD]
    exact group_product_division _ _ count C Csubset (fun i => ne_of_gt (rPositive D i v))
  have invariant (labels : (x : ↥B) → Value x.val) :
      G (replaceRetained B row labels) / Q D (replaceRetained B row labels) = G row / Q D row := by
    let changed := replaceRetained B row labels
    have sameOff (x : V) (removed : x ∉ B) : changed x = row x := by
      simp only [changed,replaceRetained,dite_eq_right removed]
    obtain ⟨stableR,stableD⟩ := complementary_prefix_ratio_factors_are_invariant_on_removed_bucket
      refMAG finite targetMAG equiv adm membership uniform parents model law compatible
      current pivot eligible rank distinct ptOrder count changed row sameOff positive
    calc
      _ = (∏ i ∈ C, ratio R i changed) / (∏ i ∈ Finset.range count \ C, ratio D i changed) :=
        residual changed
      _ = (∏ i ∈ C, ratio R i row) / (∏ i ∈ Finset.range count \ C, ratio D i row) := by
        rw [Finset.prod_congr rfl stableR,Finset.prod_congr rfl stableD]
      _ = G row / Q D row := (residual row).symm
  change Q (current \ B) row = Q current row / G row * marginalOver B G row
  exact (bucket_removal_equals_joint_touching_district_marginal refMAG finite targetMAG equiv adm
    membership uniform parents model law compatible current pivot eligible row (positive row)).trans
    (bucket_removal_ratio_is_unchanged_by_row_invariant_factor B (Q current) G (Q D)
      (qPositive D) row (GPositive row) invariant).symm

#print axioms common_dc_prefix_bucket_removal_is_actual_kernel

end CtfLean.PAGCommonEligibleBucketRemoval
