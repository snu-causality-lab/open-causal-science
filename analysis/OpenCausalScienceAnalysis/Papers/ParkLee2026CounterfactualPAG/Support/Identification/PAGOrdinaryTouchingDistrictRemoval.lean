import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryRegionDecomposition
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryActualBucketRemoval
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelContextRatios

/-! Joint marginalization of the bucket inside all actual districts
that touch it, using the exact original-PAG removal test. -/

namespace CtfLean.PAGOrdinaryTouchingDistrictRemoval

open BowDownward LatentProjection MSeparation MaximalProjectionCompletion
open AridInducingPaths NestedIntrinsicClosure ReachableAridClosures LEGResponseRepresentation
open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open PAGRootedCompletion PAGParallelPrefixPc PAGParallelBucketPcPaths PAGStandardAugmentation
open PAGSemanticCircleBuckets PAGOrdinaryActualBucketRemoval PAGOrdinaryIDPFailureTrace
open PAGParallelContextRatios PAGAncestralMarginal PAGPrincipalIrreducibleRegions LoyalMAGCompletion

open private replace_bucket_path_start from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelBucketPcPaths
open private pc_symmetric from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGPrincipalIrreducibleRegions

variable {V Bucket : Type} {reference actual : Diagram V} {bucket : V → Bucket}
variable [DecidableEq Bucket]

private theorem removable_bucket_path_heads_at_start
    {current : Finset V} {pivot s t : V} {a : Bool} {middle : List V}
    (eligible : Eligible reference current (bucketIn current bucket pivot))
    (sourceInside : s ∈ bucketIn current bucket pivot) (targetInside : t ∈ current)
    (path : BucketPcPath reference bucket (· ∈ current) s false t a middle) :
    BucketPcPath reference bucket (· ∈ current) s true t a middle := by
  classical
  have chooseHead {n : V} {b : Bool} (target : n ∈ current) (cross : bucket s ≠ bucket n)
      (edge : PcIncidence reference s false n b) : PcIncidence reference s true n b := by
    refine ⟨edge.1,edge.2.1,edge.2.2.1,?_,edge.2.2.2.2⟩
    intro _
    apply Classical.byContradiction
    intro tail
    have different : s ≠ n := fun same => cross (congrArg bucket same)
    have sCurrent : s ∈ current := (Finset.mem_filter.mp sourceInside).1
    have outside : n ∉ bucketIn current bucket pivot := fun enters =>
      cross ((Finset.mem_filter.mp sourceInside).2.trans (Finset.mem_filter.mp enters).2.symm)
    have single : PcRelated reference (· ∈ current) s n :=
      ⟨sCurrent,target,.inr ⟨[],.single different
        ⟨edge.1,edge.2.1,edge.2.2.1,nofun,nofun⟩⟩⟩
    exact eligible s sourceInside n target outside ⟨edge.1,tail⟩ single
  cases path with
  | single cross edge => exact .single cross (chooseHead targetInside cross edge)
  | prepend cross different fresh edge held rest =>
    exact .prepend cross different fresh (chooseHead held cross edge) held rest

/-- A child outside the removed bucket cannot lie in any actual
district meeting the bucket, even if that district touches a
different member of the bucket. -/
theorem eligible_bucket_has_no_child_in_touching_districts [DecidableEq V]
    {mag : Diagram V} (refMAG : BaseMAG reference) (finite : Enumerated V) (targetMAG : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag) (adm : CompatibleWith mag actual)
    (membership : BucketMarks reference bucket) (uniform : UniformPcHead reference bucket)
    {current : Finset V} (pivot : V)
    (eligible : Eligible reference current (bucketIn current bucket pivot))
    {source child : V} (sourceIn : source ∈ bucketIn current bucket pivot)
    (childOut : child ∉ bucketIn current bucket pivot)
    (touchesBucket : touches actual current (current \ bucketIn current bucket pivot) child) :
    ¬ actual.directed source child := by
  classical
  intro directed
  obtain ⟨childIn,w,inW,new,path⟩ := touchesBucket
  have wIn : w ∈ bucketIn current bucket pivot := Classical.byContradiction
    (fun absent => new (Finset.mem_sdiff.mpr ⟨inW,absent⟩))
  have same : bucket w = bucket source :=
    (Finset.mem_filter.mp wIn).2.trans (Finset.mem_filter.mp sourceIn).2.symm
  have apart : bucket w ≠ bucket child := fun joined =>
    childOut (Finset.mem_filter.mpr ⟨childIn,joined.symm.trans (Finset.mem_filter.mp wIn).2⟩)
  have cover := pc_symmetric (finite_actual_class_districts_in_original_pc refMAG finite actual mag targetMAG
    equiv adm (· ∈ current) child w childIn inW path)
  obtain ⟨_,_,equal | ⟨_,original⟩⟩ := cover
  · exact apart (congrArg bucket equal)
  obtain ⟨_,short⟩ := pc_path_has_distinct_bucket_representatives membership uniform original apart
  have headed := removable_bucket_path_heads_at_start eligible wIn childIn short
  have samePc : PcRelated reference (· ∈ current) source child :=
    ⟨(Finset.mem_filter.mp sourceIn).1,childIn,.inr ⟨_,
      (replace_bucket_path_start uniform (a := false) headed same).is_pc_path⟩⟩
  exact eligible source sourceIn child childIn childOut (actual_parent_is_possible refMAG targetMAG equiv adm directed) samePc

variable [DecidableEq V] {Value : V → Type} [∀ v, Fintype (Value v)]
variable {State : Type} {graph : WorldTerms.Graph V}

noncomputable def touchingDistricts (actual : Diagram V) (current remove : Finset V) : Finset V :=
  @Finset.filter V (touches actual current (current \ remove)) (fun _ => Classical.propDecidable _) current

theorem mem_touchingDistricts {current remove : Finset V} {v : V} :
    v ∈ touchingDistricts actual current remove ↔ touches actual current (current \ remove) v :=
  (@Finset.mem_filter V (touches actual current (current \ remove)) (fun _ => Classical.propDecidable _)
    current v).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩

set_option maxHeartbeats 2700000 in
theorem bucket_removal_equals_joint_touching_district_marginal
    {mag : Diagram V} (refMAG : BaseMAG reference) (finite : Enumerated V) (targetMAG : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag) (adm : CompatibleWith mag actual)
    (membership : BucketMarks reference bucket) (uniform : UniformPcHead reference bucket)
    (parents : ∀ p x, graph.parent p x ↔ actual.directed p x)
    (model : LocalModel Value State graph) (law : FiniteLaw State ℝ)
    (compatible : ∀ X Y, Nonadjacent (Spouses actual) X Y →
      Independent (mass law) (model.stateBlock X) (model.stateBlock Y))
    (current : Finset V) (pivot : V)
    (eligible : Eligible reference current (bucketIn current bucket pivot))
    (row : Valuation Value) (positive : 0 < observedMass model.toModel law row) :
    let B := bucketIn current bucket pivot
    let D := touchingDistricts actual current B
    let Q := fun scope : Finset V => kernelMass model.toModel law (· ∈ scope)
    Q (current \ B) row = Q current row / Q D row * marginalOver B (Q D) row := by
  classical
  dsimp only
  let B := bucketIn current bucket pivot
  let D := touchingDistricts actual current B
  let R : V → Prop := fun x => x ∈ current ∧ x ∉ D
  have Binside : B ⊆ D := by
    intro x removed
    have inCurrent : x ∈ current := (Finset.mem_filter.mp removed).1
    exact mem_touchingDistricts.mpr ⟨inCurrent,x,inCurrent,fun kept => (Finset.mem_sdiff.mp kept).2 removed,.refl _⟩
  have touchSeparation : Nonadjacent (Spouses actual) (· ∈ D) R := by
    refine ⟨fun _ inD inR => inR.2 inD,?_⟩
    intro x y inD inR
    have ⟨xIn,w,wIn,new,path⟩ := mem_touchingDistricts.mp inD
    have excludes (back : Spouses actual y x) : False :=
      inR.2 (mem_touchingDistricts.mpr
        ⟨inR.1,w,wIn,new,ancestor_trans (.tail (.refl _) ⟨inR.1,xIn,back⟩) path⟩)
    exact ⟨fun p => excludes (p.elim Or.inr Or.inl),excludes⟩
  have splitOld : (· ∈ current) = fun x => x ∈ D ∨ R x := by
    funext x
    apply propext
    exact ⟨fun active => if h : x ∈ D then .inl h else .inr ⟨active,h⟩,
      fun h => h.elim (fun inD => (mem_touchingDistricts.mp inD).1) And.left⟩
  have splitNew : (· ∈ current \ B) = fun x => x ∈ D \ B ∨ R x := by
    funext x
    apply propext
    constructor
    · intro active
      obtain ⟨good,keep⟩ := Finset.mem_sdiff.mp active
      by_cases held : x ∈ D
      · exact .inl (Finset.mem_sdiff.mpr ⟨held,keep⟩)
      · exact .inr ⟨good,held⟩
    · intro active
      rcases active with left | right
      · obtain ⟨inD,keep⟩ := Finset.mem_sdiff.mp left
        exact Finset.mem_sdiff.mpr ⟨(mem_touchingDistricts.mp inD).1,keep⟩
      · exact Finset.mem_sdiff.mpr ⟨right.1,fun removed => right.2 (Binside removed)⟩
  have newSep : Nonadjacent (Spouses actual) (· ∈ D \ B) R :=
    ⟨fun x held => touchSeparation.1 x (Finset.mem_sdiff.mp held).1,
      fun x y held => touchSeparation.2 x y (Finset.mem_sdiff.mp held).1⟩
  have ancestral : RandomAncestral actual (· ∈ D) (· ∈ D \ B) := by
    refine ⟨fun _ keep => (Finset.mem_sdiff.mp keep).1,?_⟩
    intro p x inP keep path
    refine Finset.mem_sdiff.mpr ⟨inP,?_⟩
    have stays := (Finset.mem_sdiff.mp keep).2
    clear keep inP
    induction path with
    | refl => exact stays
    | tail _ step ih =>
      apply ih
      intro removed
      exact eligible_bucket_has_no_child_in_touching_districts refMAG finite targetMAG equiv adm
        membership uniform pivot eligible removed stays (mem_touchingDistricts.mp step.2.1) step.2.2
  have removes : D \ (D \ B) = B := by
    ext x
    constructor
    · intro stays
      obtain ⟨inD,notRemain⟩ := Finset.mem_sdiff.mp stays
      exact Classical.byContradiction (fun out => notRemain (Finset.mem_sdiff.mpr ⟨inD,out⟩))
    · intro inside
      exact Finset.mem_sdiff.mpr ⟨Binside inside,fun keep => (Finset.mem_sdiff.mp keep).2 inside⟩
  have marg := ancestral_marginal_eq_hard_kernel actual parents ancestral model.toModel law
  rw [removes] at marg
  have oldProduct : kernelMass model.toModel law (· ∈ current) row =
      kernelMass model.toModel law (· ∈ D) row * kernelMass model.toModel law R row := by
    rw [splitOld]
    exact kernelMass_split model law _ _ row (compatible _ _ touchSeparation)
  have newProduct : kernelMass model.toModel law (· ∈ current \ B) row =
      kernelMass model.toModel law (· ∈ D \ B) row * kernelMass model.toModel law R row := by
    rw [splitNew]
    exact kernelMass_split model law _ _ row (compatible _ _ newSep)
  have oldRatio := (div_eq_iff (ne_of_gt (positive_kernel_of_positive_observation model.toModel law
    (· ∈ D) row positive))).mpr (oldProduct.trans (mul_comm _ _))
  rw [newProduct, ← congrFun marg row, oldRatio, mul_comm]

#print axioms eligible_bucket_has_no_child_in_touching_districts
#print axioms bucket_removal_equals_joint_touching_district_marginal

end CtfLean.PAGOrdinaryTouchingDistrictRemoval
