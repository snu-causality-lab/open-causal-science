module
public import OpenCausalScience.Papers.HeGeng2008.SingletonPartitions

/-!
# Cost-constrained singleton experiments in LazyIter

Ahmaditeshnizi et al. (2020), §5.2, maximize the minimum number of
oriented edges after a batch of separate singleton interventions.
This reference computes the objective by filtering the list of
observational DAG extensions on the jointly revealed cut directions.
It checks the objective directly on the finite class.

* https://proceedings.mlr.press/v119/ahmaditeshnizi20a.html
* https://github.com/teshnizi/LazyIter#usage
-/

namespace OpenCausalScience.Papers.AhmaditeshniziEtAl2020.BudgetedDesign

open OpenCausalScience.Papers.HeGeng2008.SingletonPartitions (Arrow dagMasks)

@[expose] public section

/-- An edge direction is revealed if any experiment cuts that edge. -/
def cutPositions (skeleton : List Arrow) (regimes : List (List Nat)) : List Nat :=
  skeleton.zipIdx |>.filterMap fun ((u, v), i) =>
    if regimes.any (fun target => target.contains u != target.contains v) then some i else none

def agrees (cut : List Nat) (truth guess : Nat) : Bool :=
  cut.all fun i => truth.testBit i == guess.testBit i

/-- Every candidate agreeing on the observed cut agrees on the given edge. -/
def forced (cut masks : List Nat) (truth edge : Nat) : Bool :=
  masks.all fun guess => !agrees cut truth guess || truth.testBit edge == guess.testBit edge

theorem forced_mono (before after : List Nat) (included : ∀ i ∈ before, i ∈ after)
    {masks : List Nat} {truth edge : Nat} (known : forced before masks truth edge = true) :
    forced after masks truth edge = true := by
  rw [forced, List.all_eq_true] at known ⊢
  intro guess member
  have initial := known guess member
  cases h : agrees after truth guess with
  | false => simp
  | true =>
    have beforeAgrees : agrees before truth guess = true := by
      rw [agrees, List.all_eq_true] at h ⊢
      intro i hi
      exact h i (included i hi)
    simpa [beforeAgrees] using initial

def directionCount (skeleton : List Arrow) (cut masks : List Nat) (truth : Nat) : Nat :=
  ((List.range skeleton.length).filter (forced cut masks truth)).length

/-- Eq. (2)'s worst-case count. An empty observational class has no score. -/
def guaranteedOrientations (skeleton : List Arrow) (masks : List Nat)
    (regimes : List (List Nat)) : Option Nat :=
  let cut := cutPositions skeleton regimes
  (masks.map (directionCount skeleton cut masks)).min?

def batches : List Nat → List (List Nat)
  | [] => [[]]
  | v :: rest =>
    let tail := batches rest
    tail ++ tail.map (v :: ·)

def budgetFeasibleScores (vertices : List Nat) (skeleton : List Arrow) (masks : List Nat)
    (cost : Nat → Nat) (budget : Nat) : List (List Nat × Nat) :=
  (batches vertices).filterMap fun batch => do
    if budget < (batch.map cost).sum then none
    else
      let score ← guaranteedOrientations skeleton masks (batch.map fun v => [v])
      some (batch, score)

def triangle : List Arrow := [(0, 1), (0, 2), (1, 2)]

theorem triangle_separate_vs_joint :
    let masks := dagMasks [0, 1, 2] triangle
    guaranteedOrientations triangle masks [[0], [1]] = some 3 ∧
    guaranteedOrientations triangle masks [[0, 1]] = some 2 := by
  decide

def authorVertices : List Nat := List.range 7

def authorSkeleton : List Arrow :=
  [(0, 1), (0, 3), (0, 6), (1, 3), (2, 4), (2, 5),
   (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

def authorMasks : List Nat :=
  [1, 65, 67, 71, 193, 196, 197, 199, 204, 206, 207,
   257, 769, 1025, 1153, 1217, 1537, 1553, 1585, 1793, 1825, 1841]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem author_fixture_exact_masks : dagMasks authorVertices authorSkeleton = authorMasks := by
  decide +kernel

theorem author_fixture_dag_count : authorMasks.length = 22 := by decide

/-- Choose costs so that targeting either 0 or 4 costs one and all other
vertices exceed the budget of two. -/
def authorCosts (v : Nat) : Nat := if v == 0 || v == 4 then 1 else 3

theorem author_fixture_budgeted_design :
    budgetFeasibleScores authorVertices authorSkeleton authorMasks authorCosts 0 = [([], 0)] ∧
    budgetFeasibleScores authorVertices authorSkeleton authorMasks authorCosts 2 =
      [([], 0), ([4], 4), ([0], 4), ([0, 4], 8)] := by
  decide +kernel

end
end OpenCausalScience.Papers.AhmaditeshniziEtAl2020.BudgetedDesign
