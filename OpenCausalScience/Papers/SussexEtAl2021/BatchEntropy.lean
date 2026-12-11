module

public import OpenCausalScience.Papers.HeGeng2008.SingletonPartitions

/-!
# Exact outcome counts for entropy-greedy batch design

This module formalizes the finite exact-count specialization of the
selection rule cited in Sussex, Uhler and Krause (2021), §4.2. It starts
from a supplied list of equally weighted compatible DAGs and a supplied
pool of known perfect-intervention target sets.
https://proceedings.neurips.cc/paper/2021/file/06d5ae105ea1bea4d800bc96491876e9-Paper.pdf#page=7
-/

namespace OpenCausalScience.Papers.SussexEtAl2021.BatchEntropy

open OpenCausalScience.Papers.HeGeng2008.SingletonPartitions (Arrow dagMasks insertOrdered orient)

@[expose] public section

/-- The directed edges exposed by one experiment. -/
def cutArrows (target : Nat → Bool) (arrows : List Arrow) : List Arrow :=
  arrows.filter fun (u, v) => target u != target v

theorem cut_arrows_complement (target : Nat → Bool) (arrows : List Arrow) :
    cutArrows (fun v => !target v) arrows = cutArrows target arrows := by
  apply List.filter_congr
  intro edge _
  obtain ⟨u, v⟩ := edge
  cases hu : target u <;> cases hv : target v <;> simp [hu, hv]

abbrev Target := List Nat

/-- Keep one separate outcome per performed experiment. All candidates use
the same ordering of their underlying undirected edges. -/
def jointOutcome (experiments : List Target) (arrows : List Arrow) : List (List Arrow) :=
  experiments.map fun target => cutArrows target.contains arrows

def increment [DecidableEq α] (key : α) : List (α × Nat) → List (α × Nat)
  | [] => [(key, 1)]
  | (label, count) :: rest =>
      if key = label then (label, count + 1) :: rest else (label, count) :: increment key rest

private theorem increment_total [DecidableEq α] (key : α) (counts : List (α × Nat)) :
    ((increment key counts).map Prod.snd).sum = (counts.map Prod.snd).sum + 1 := by
  induction counts with
  | nil => simp [increment]
  | cons entry rest ih =>
    obtain ⟨label, count⟩ := entry
    by_cases h : key = label <;> simp [increment, h, ih] <;> omega

/-- Count outcomes in order of their first occurrence among the candidates. -/
def outcomeHistogram [DecidableEq α] (keys : List α) : List (α × Nat) :=
  keys.foldl (fun counts key => increment key counts) []

private theorem histogram_total_acc [DecidableEq α] (keys : List α) (counts : List (α × Nat)) :
    ((keys.foldl (fun counts key => increment key counts) counts).map Prod.snd).sum =
      (counts.map Prod.snd).sum + keys.length := by
  induction keys generalizing counts with
  | nil => simp
  | cons key rest ih =>
    simp only [List.foldl_cons, List.length_cons, ih, increment_total]
    omega

theorem histogram_total [DecidableEq α] (keys : List α) :
    ((outcomeHistogram keys).map Prod.snd).sum = keys.length := by
  simpa [outcomeHistogram] using histogram_total_acc keys []

/-- The contribution of each outcome label to the histogram. -/
def recordedCount [DecidableEq α] (key : α) (counts : List (α × Nat)) : Nat :=
  ((counts.filter fun entry => decide (entry.1 = key)).map Prod.snd).sum

private theorem increment_recorded_count [DecidableEq α] (key entry : α)
    (counts : List (α × Nat)) :
    recordedCount key (increment entry counts) =
      recordedCount key counts + (if entry = key then 1 else 0) := by
  induction counts with
  | nil => by_cases h : entry = key <;> simp [increment, recordedCount, h]
  | cons pair rest ih =>
    obtain ⟨label, count⟩ := pair
    by_cases placed : entry = label
    · subst entry
      by_cases same : label = key <;> simp [increment, recordedCount, same] <;> omega
    · by_cases same : label = key
      · subst label
        simp [increment, placed, recordedCount] at ih ⊢
        omega
      · simpa [increment, placed, recordedCount, same] using ih

private theorem histogram_recorded_count_acc [DecidableEq α] (key : α) (keys : List α)
    (counts : List (α × Nat)) :
    recordedCount key (keys.foldl (fun counts entry => increment entry counts) counts) =
      recordedCount key counts + keys.countP (fun entry => decide (entry = key)) := by
  induction keys generalizing counts with
  | nil => simp
  | cons head rest ih =>
    simp only [List.foldl_cons, ih, increment_recorded_count, List.countP_cons, decide_eq_true_eq]
    by_cases h : head = key <;> simp [h] <;> omega

theorem histogram_recorded_count [DecidableEq α] (key : α) (keys : List α) :
    recordedCount key (outcomeHistogram keys) = keys.countP (fun entry => decide (entry = key)) := by
  simpa [outcomeHistogram, recordedCount] using histogram_recorded_count_acc key keys []

def batchCounts (candidates : List (List Arrow)) (experiments : List Target) : List Nat :=
  (outcomeHistogram (candidates.map (jointOutcome experiments))).map Prod.snd

theorem batch_counts_sum (candidates : List (List Arrow)) (experiments : List Target) :
    (batchCounts candidates experiments).sum = candidates.length := by
  simp [batchCounts, histogram_total]

/-- At a fixed total, the logarithm of this integer gives the
size-weighted log term of Shannon entropy. -/
def entropyKey (counts : List Nat) : Nat :=
  counts.foldl (fun product count => product * count ^ count) 1

theorem singleton_entropy_key
    (blocks : List OpenCausalScience.Papers.HeGeng2008.SingletonPartitions.Outcome) :
    entropyKey (OpenCausalScience.Papers.HeGeng2008.SingletonPartitions.outcomeSizes blocks) =
      OpenCausalScience.Papers.HeGeng2008.SingletonPartitions.entropyProduct blocks := rfl

def nextTarget (candidates : List (List Arrow)) (batch pool : List Target) : Option Target :=
  pool.minOn? fun target => entropyKey (batchCounts candidates (batch ++ [target]))

theorem next_target_minimizes_key (candidates : List (List Arrow)) (batch pool : List Target)
    {target alternative : Target} (selected : nextTarget candidates batch pool = some target)
    (available : alternative ∈ pool) :
    entropyKey (batchCounts candidates (batch ++ [target])) ≤
      entropyKey (batchCounts candidates (batch ++ [alternative])) := by
  have h := List.apply_get_minOn?_le_of_mem
    (f := fun target => entropyKey (batchCounts candidates (batch ++ [target]))) available
  change pool.minOn? (fun option => entropyKey (batchCounts candidates (batch ++ [option]))) =
    some target at selected
  simpa [selected] using h

theorem next_target_first_of_minimal (candidates : List (List Arrow)) (batch : List Target)
    (head : Target) (tail : List Target)
    (least : ∀ other ∈ head :: tail,
      entropyKey (batchCounts candidates (batch ++ [head])) ≤
        entropyKey (batchCounts candidates (batch ++ [other]))) :
    nextTarget candidates batch (head :: tail) = some head := by
  unfold nextTarget
  rw [List.minOn?_eq_some_minOn (by simp), List.minOn_eq_head _ least]
  rfl

def greedy (candidates : List (List Arrow)) : Nat → List Target → List Target → List Target
  | 0, batch, _ => batch
  | budget + 1, batch, pool =>
    match nextTarget candidates batch pool with
    | none => batch
    | some winner => greedy candidates budget (batch ++ [winner]) (pool.erase winner)

/-- Run the selected-pool rule. Targets are already normalized and meet
the target size limit. Duplicates are removed in first occurrence order. -/
def selectBatch (candidates : List (List Arrow)) (budget : Nat) (pool : List Target) : List Target :=
  greedy candidates budget [] pool.eraseDups

def triangleEdges : List Arrow := [(0, 1), (0, 2), (1, 2)]

def triangleCandidates : List (List Arrow) :=
  (dagMasks [0, 1, 2] triangleEdges).map (orient triangleEdges)

def trianglePool : List Target := [[0, 1], [0], [2]]

def sortedCounts (candidates : List (List Arrow)) (batch : List Target) : List Nat :=
  (batchCounts candidates batch).foldl (fun counts count =>
    insertOrdered (fun a b => decide (a ≤ b)) count counts) []

theorem triangle_class_count : triangleCandidates.length = 6 := by cbv <;> decide

theorem triangle_first_round :
    trianglePool.map (fun target => sortedCounts triangleCandidates [target]) =
      [[1, 1, 2, 2], [1, 1, 2, 2], [1, 1, 2, 2]] ∧
    trianglePool.map (fun target => entropyKey (batchCounts triangleCandidates [target])) =
      [16, 16, 16] ∧
    nextTarget triangleCandidates [] trianglePool = some [0, 1] := by
  refine ⟨by cbv, by cbv, ?_⟩
  apply next_target_first_of_minimal
  intro other member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> cbv

theorem triangle_second_round :
    sortedCounts triangleCandidates [[0, 1], [0]] = [1, 1, 1, 1, 1, 1] ∧
    sortedCounts triangleCandidates [[0, 1], [2]] = [1, 1, 2, 2] ∧
    entropyKey (batchCounts triangleCandidates [[0, 1], [0]]) = 1 ∧
    entropyKey (batchCounts triangleCandidates [[0, 1], [2]]) = 16 := by cbv <;> decide

theorem triangle_greedy_batch :
    selectBatch triangleCandidates 0 trianglePool = [] ∧
    selectBatch triangleCandidates 1 trianglePool = [[0, 1]] ∧
    selectBatch triangleCandidates 2 trianglePool = [[0, 1], [0]] := by
  have unique : trianglePool.eraseDups = trianglePool := by cbv
  have remaining : trianglePool.erase [0, 1] = [[0], [2]] := by cbv
  have first := triangle_first_round.2.2
  have second : nextTarget triangleCandidates [[0, 1]] [[0], [2]] = some [0] := by
    apply next_target_first_of_minimal
    intro other member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> cbv
  simp [selectBatch, unique, greedy, first, remaining, second]

end

end OpenCausalScience.Papers.SussexEtAl2021.BatchEntropy
