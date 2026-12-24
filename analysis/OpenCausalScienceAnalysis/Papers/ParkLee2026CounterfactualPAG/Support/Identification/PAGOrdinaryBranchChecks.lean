import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryIDPFailureTrace

/-! Reflect the two recursive Identify tests into finite Boolean scans,
using supplied pair tests for possible parents and induced pc paths. -/
namespace CtfLean.PAGOrdinaryBranchChecks

open BowDownward PAGRootedCompletion PAGParallelPrefixPc
open PAGOrdinaryActualBucketRemoval PAGOrdinaryBoundaryRemoval PAGOrdinaryIDPFailureTrace
open PAGStalledIDPSourceChoice

variable {V Bucket : Type} [DecidableEq V] [DecidableEq Bucket]
variable {reference : Diagram V} {bucket : V → Bucket}

structure PairTests (reference : Diagram V) where
  vertices : List V
  covers : ∀ v, v ∈ vertices
  possible : V → V → Bool
  pc : Finset V → V → V → Bool
  possible_exact : ∀ a b, possible a b = true ↔ possibleParent reference a b
  pc_exact : ∀ scope a b, pc scope a b = true ↔ PcRelated reference (· ∈ scope) a b

def eligibleCheck (tests : PairTests reference) (current remove : Finset V) : Bool :=
  tests.vertices.all fun source =>
    if source ∈ remove then
      tests.vertices.all fun child =>
        !(decide (child ∈ current ∧ child ∉ remove) &&
          (tests.possible source child && tests.pc current source child))
    else true

theorem eligibleCheck_exact (tests : PairTests reference) (current remove : Finset V) :
    eligibleCheck tests current remove = true ↔ Eligible reference current remove := by
  simp only [eligibleCheck, List.all_eq_true]
  constructor
  · intro yes source inRemove child active outside parent pc
    have known := yes source (tests.covers source)
    rw [ite_eq_left inRemove,List.all_eq_true] at known
    have denied := known child (tests.covers child)
    have activeBit : decide (child ∈ current ∧ child ∉ remove) = true :=
      decide_eq_true ⟨active,outside⟩
    simp [activeBit, (tests.possible_exact _ _).mpr parent, (tests.pc_exact _ _ _).mpr pc] at denied
  · intro goal source _
    by_cases inRemove : source ∈ remove
    · rw [ite_eq_left inRemove,List.all_eq_true]
      intro child _
      cases parents : tests.possible source child with
      | false => simp
      | true =>
        cases connected : tests.pc current source child with
        | false => simp
        | true =>
          by_cases active : child ∈ current ∧ child ∉ remove
          · exact (goal source inRemove child active.1 active.2
              ((tests.possible_exact _ _).mp parents) ((tests.pc_exact _ _ _).mp connected)).elim
          · simp [active]
    · simp [inRemove]

def regionBit (tests : PairTests reference) (bucket : V → Bucket) (scope seed : Finset V) (x : V) : Bool :=
  tests.vertices.any fun s => decide (s ∈ seed) &&
    tests.vertices.any fun t => decide (t ∈ scope ∧ bucket t = bucket x) && tests.pc scope s t

def regionCode (tests : PairTests reference) (bucket : V → Bucket) (scope seed : Finset V) : Finset V :=
  scope.filter fun x => regionBit tests bucket scope seed x = true

theorem regionCode_exact (tests : PairTests reference) (bucket : V → Bucket) (scope seed : Finset V) :
    regionCode tests bucket scope seed = region reference bucket scope seed := by
  ext x
  rw [regionCode,Finset.mem_filter,mem_region]
  simp only [regionBit,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,tests.pc_exact]
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨s,_,inSeed,t,_,⟨inScope,eq⟩,linked⟩
    exact ⟨s,inSeed,t,inScope,eq,linked⟩
  · rintro ⟨s,inSeed,t,inScope,eq,linked⟩
    exact ⟨s,tests.covers _,inSeed,t,tests.covers _,⟨inScope,eq⟩,linked⟩

def removals (tests : PairTests reference) (bucket : V → Bucket)
    (current target : Finset V) : Option V :=
  tests.vertices.find? fun v =>
    decide (v ∈ current ∧ v ∉ target) && eligibleCheck tests current (bucketIn current bucket v)

def decompositions (tests : PairTests reference) (bucket : V → Bucket) (target : Finset V) : Option V :=
  tests.vertices.find? fun v =>
    decide (v ∈ target ∧ regionCode tests bucket target (bucketIn target bucket v) ≠ target)

theorem picked_removal (tests : PairTests reference) {current target : Finset V} {v : V}
    (picked : removals tests bucket current target = some v) :
    v ∈ current ∧ v ∉ target ∧ Eligible reference current (bucketIn current bucket v) := by
  unfold removals at picked
  have result := List.find?_some picked
  simp only [Bool.and_eq_true,decide_eq_true_eq,eligibleCheck_exact] at result
  exact ⟨result.1.1,result.1.2,result.2⟩

theorem picked_decomposition (tests : PairTests reference) {target : Finset V} {v : V}
    (picked : decompositions tests bucket target = some v) :
    v ∈ target ∧ region reference bucket target (bucketIn target bucket v) ⊂ target := by
  unfold decompositions at picked
  have result := List.find?_some picked
  rw [decide_eq_true_eq,regionCode_exact] at result
  exact ⟨result.1,Finset.ssubset_iff_subset_ne.mpr ⟨region_is_subset _ _,result.2⟩⟩

theorem no_removal (tests : PairTests reference) {current target : Finset V}
    (failed : removals tests bucket current target = none) :
    noAvailableRemoval reference bucket current target := by
  unfold removals at failed
  intro v present outside eligible
  have avoided := (List.find?_eq_none.mp failed) v (tests.covers v)
  simp [present,outside,(eligibleCheck_exact _ _ _).mpr eligible] at avoided

theorem no_decomposition (tests : PairTests reference) {target : Finset V}
    (failed : decompositions tests bucket target = none) :
    ∀ v ∈ target, region reference bucket target (bucketIn target bucket v) = target := by
  unfold decompositions at failed
  intro v chosen
  have avoided := (List.find?_eq_none.mp failed) v (tests.covers v)
  simpa [chosen,regionCode_exact] using avoided

theorem failed_tests_give_stalled (tests : PairTests reference) {current target : Finset V}
    (nonempty : target.Nonempty) (strict : target ⊂ current)
    (wholeCurrent : IsWhole bucket current) (wholeTarget : IsWhole bucket target)
    (noneRemoved : removals tests bucket current target = none)
    (noneDecomposed : decompositions tests bucket target = none) :
    StalledFrame reference bucket current target := by
  refine ⟨nonempty,strict,wholeCurrent,wholeTarget,?_,?_⟩
  · intro v active outside
    have same : bucketIn current bucket v =
        @Finset.filter V (fun x => bucket x = bucket v) (fun _ => Classical.propDecidable _) current := by
      ext w
      unfold bucketIn
      exact (@Finset.mem_filter V (fun x => bucket x = bucket v) (fun _ => inferInstance) current w).trans
        (@Finset.mem_filter V (fun x => bucket x = bucket v) (fun _ => Classical.propDecidable _) current w).symm
    simpa only [same] using no_removal tests noneRemoved v active outside
  · intro v present x wanted
    have full := no_decomposition tests noneDecomposed v present
    have regionMember := mem_region.mp (full.symm ▸ wanted)
    obtain ⟨_,s,seed,t,found,tag,link⟩ := regionMember
    obtain ⟨seedInside,seedTag⟩ := Finset.mem_filter.mp seed
    exact ⟨s,seedInside,seedTag,t,found,tag,link⟩

#print axioms regionCode_exact
#print axioms failed_tests_give_stalled

end CtfLean.PAGOrdinaryBranchChecks
