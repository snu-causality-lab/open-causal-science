import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryBranchChecks
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryRegionDecomposition
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryIDPSuccessTrace

/-! Execute the structural part of Identify with an explicit fuel bound.
Every result admits its corresponding success or failure trace. -/
namespace CtfLean.PAGOrdinaryIDPExecution

open BowDownward PAGOrdinaryBoundaryRemoval
open PAGOrdinaryIDPFailureTrace PAGOrdinaryIDPSuccessTrace
open PAGOrdinaryBranchChecks PAGOrdinaryRegionDecomposition

variable {V Bucket : Type} [DecidableEq V] [DecidableEq Bucket]
variable {reference : Diagram V} {bucket : V → Bucket}

def subtargetCode (tests : PairTests reference) (bucket : V → Bucket)
    (target : Finset V) (v : V) : List (Finset V) :=
  let left := regionCode tests bucket target (bucketIn target bucket v)
  let right := regionCode tests bucket target (target \ left)
  [left,right,left ∩ right]

theorem subtargetCode_exact (tests : PairTests reference) (bucket : V → Bucket)
    (target : Finset V) (v : V) :
    subtargetCode tests bucket target v = subtargets reference bucket target v := by
  simp only [subtargetCode,subtargets,regionCode_exact]

def run (tests : PairTests reference) (bucket : V → Bucket) :
    Nat → Finset V → Finset V → Bool
  | 0, _, _ => false
  | fuel+1, current, target =>
    if target = ∅ then true
    else if target = current then true
    else match removals tests bucket current target with
      | some v => run tests bucket fuel (current \ bucketIn current bucket v) target
      | none =>
        match decompositions tests bucket target with
        | none => false
        | some v => (subtargetCode tests bucket target v).all (run tests bucket fuel current)

private theorem removed_subcall {current target : Finset V} {v : V}
    (subset : target ⊆ current) (whole : IsWhole bucket current) (targetWhole : IsWhole bucket target)
    (inside : v ∈ current) (outside : v ∉ target) :
    let next := current \ bucketIn current bucket v
    target ⊆ next ∧ IsWhole bucket next ∧ next.card < current.card := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro x present
    exact Finset.mem_sdiff.mpr ⟨subset present,fun removed =>
      outside (targetWhole x v present (Finset.mem_filter.mp removed).2)⟩
  · intro x y present same
    obtain ⟨inCurrent,stays⟩ := Finset.mem_sdiff.mp present
    refine Finset.mem_sdiff.mpr ⟨whole x y inCurrent same,fun inBlock => stays ?_⟩
    exact Finset.mem_filter.mpr ⟨inCurrent,same.trans (Finset.mem_filter.mp inBlock).2⟩
  · apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.sdiff_subset,fun equal => ?_⟩
    have present : v ∈ current \ bucketIn current bucket v := equal.symm ▸ inside
    have removed : v ∈ bucketIn current bucket v := Finset.mem_filter.mpr ⟨inside,rfl⟩
    exact (Finset.mem_sdiff.mp present).2 removed

private theorem child_whole {target child : Finset V} {v : V} (whole : IsWhole bucket target)
    (member : child ∈ subtargets reference bucket target v) : IsWhole bucket child := by
  let left := region reference bucket target (bucketIn target bucket v)
  let right := region reference bucket target (target \ left)
  have sameLeft : IsWhole bucket left := region_keeps_whole_buckets whole
  have sameRight : IsWhole bucket right := region_keeps_whole_buckets whole
  change child ∈ [left,right,left ∩ right] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · exact sameLeft
  · exact sameRight
  · exact intersection_keeps_whole_buckets sameLeft sameRight

private theorem all_false_has_failure {A : Type*} (test : A → Bool) (scope : List A)
    (denied : scope.all test = false) : ∃ x ∈ scope, test x = false := by
  induction scope with
  | nil => simp at denied
  | cons x xs ih =>
    cases verdict : test x with
    | false => exact ⟨x,List.mem_cons_self,verdict⟩
    | true =>
      have rest : xs.all test = false := by simpa [verdict] using denied
      obtain ⟨w,listed,fails⟩ := ih rest
      exact ⟨w,List.mem_cons_of_mem _ listed,fails⟩

theorem run_has_traces (tests : PairTests reference) (fuel : Nat) {current target : Finset V}
    (enough : current.card + target.card < fuel) (contained : target ⊆ current)
    (wholeCurrent : IsWhole bucket current) (wholeTarget : IsWhole bucket target) :
    (run tests bucket fuel current target = true → IdentifySuccessTrace reference bucket current target) ∧
    (run tests bucket fuel current target = false → IdentifyFailureTrace reference bucket current target) := by
  induction fuel generalizing current target with
  | zero => omega
  | succ fuel ih =>
    by_cases empty : target = ∅
    · subst target
      have success : run tests bucket (fuel+1) current ∅ = true := by simp [run]
      exact ⟨fun _ => .base_empty _,fun failure => by cases success.symm.trans failure⟩
    by_cases same : target = current
    · subst target
      have success : run tests bucket (fuel+1) current current = true := by simp [run]
      exact ⟨fun _ => .base_equal _,fun failure => by cases success.symm.trans failure⟩
    have nonempty := Finset.nonempty_iff_ne_empty.mpr empty
    have strict := Finset.ssubset_iff_subset_ne.mpr ⟨contained,same⟩
    cases pick : removals tests bucket current target with
    | some v =>
      obtain ⟨present,outside,eligible⟩ := picked_removal tests pick
      obtain ⟨keep,newWhole,smaller⟩ := removed_subcall contained wholeCurrent wholeTarget present outside
      have actual := ih (by omega) keep newWhole wholeTarget
      simp only [run,ite_eq_right empty,ite_eq_right same,pick]
      exact ⟨fun yes => .removed nonempty strict present outside wholeTarget eligible (actual.1 yes),
        fun no => .removed nonempty strict present outside wholeTarget eligible (actual.2 no)⟩
    | none =>
      cases splitResult : decompositions tests bucket target with
      | none =>
        simp only [run,ite_eq_right empty,ite_eq_right same,pick,splitResult]
        exact ⟨fun impossible => (by cases impossible),
          fun _ => .stalled (failed_tests_give_stalled tests nonempty strict wholeCurrent wholeTarget pick splitResult)⟩
      | some v =>
        obtain ⟨inside,proper⟩ := picked_decomposition tests splitResult
        have outcomes (child : Finset V) (member : child ∈ subtargets reference bucket target v) :=
          let narrower := proper_first_region_gives_strict_subtargets inside proper member
          let smaller := Finset.card_lt_card narrower
          ih (current := current) (target := child) (by omega)
            (narrower.le.trans contained) wholeCurrent (child_whole wholeTarget member)
        simp only [run,ite_eq_right empty,ite_eq_right same,pick,splitResult,subtargetCode_exact]
        constructor
        · intro succeeds
          exact .decomposed nonempty strict inside (no_removal tests pick) proper
            (fun child member => (outcomes child member).1 ((List.all_eq_true.mp succeeds) child member))
        · intro fails
          obtain ⟨child,chosen,failed⟩ := all_false_has_failure _ _ fails
          exact .decomposed nonempty strict inside (no_removal tests pick) proper chosen
            ((outcomes child chosen).2 failed)

def execute (tests : PairTests reference) (bucket : V → Bucket) (current target : Finset V) : Bool :=
  run tests bucket (current.card+target.card+1) current target

theorem execute_has_traces (tests : PairTests reference) {current target : Finset V}
    (contained : target ⊆ current) (wholeCurrent : IsWhole bucket current) (wholeTarget : IsWhole bucket target) :
    (execute tests bucket current target = true → IdentifySuccessTrace reference bucket current target) ∧
    (execute tests bucket current target = false → IdentifyFailureTrace reference bucket current target) :=
  run_has_traces tests _ (Nat.lt_succ_self _) contained wholeCurrent wholeTarget

#print axioms execute_has_traces

end CtfLean.PAGOrdinaryIDPExecution
