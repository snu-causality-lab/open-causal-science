module
public import OpenCausalScience.Probability.FiniteSummation

/-! # The fixed-confidence AGFN expert model

The four labels describe the edge of an ordered representation of an
unordered vertex pair. Equation (4) gives a categorical response row.
Under conditional independence and a common accuracy, Lemma 4.1 reduces
the product likelihood to the count of matching responses. The posterior
is normalized on positive evidence mass.

Definition 4.2 and Algorithm 2 average the entropy after each possible
response using the response probabilities under the specified prior.
The fixture records those probabilities and the resulting posterior rows.
Sources: Information Sciences 756 (2026), 123816, pp. 10–13 and Appendix A.3.
https://doi.org/10.1016/j.ins.2026.123816
-/

namespace OpenCausalScience.Papers.DaSilvaEtAl2026.ExpertFeedback

open OpenCausalScience.Probability.FiniteSummation (sumOver sum_congr sum_mul_left sum_mul_right
  sum_swap)

@[expose] public section

inductive Relation
  | none | forward | backward | bidirected
  deriving DecidableEq

def labels : List Relation := [.none, .forward, .backward, .bidirected]

/-- Equation (4), using the same accuracy for each answer to this pair. -/
def responseMass (accuracy : Rat) (truth response : Relation) : Rat :=
  if response = truth then accuracy else (1 - accuracy) / 3

theorem response_mass_normalized (accuracy : Rat) (truth : Relation) :
    sumOver labels (responseMass accuracy truth) = 1 := by
  let wrong := (1 - accuracy) / 3
  have three : wrong + (wrong + wrong) = wrong * 3 := by
    calc
      wrong + (wrong + wrong) = wrong * (1 + (1 + 1)) := by
        rw [Rat.mul_add, Rat.mul_add, Rat.mul_one]
      _ = wrong * 3 := congrArg (wrong * ·) (by decide +kernel : (1 : Rat) + (1 + 1) = 3)
  have normalized : accuracy + (wrong + (wrong + wrong)) = 1 := by
    rw [three]
    have cancel : wrong * 3 = 1 - accuracy :=
      Rat.div_mul_cancel (by decide)
    rw [cancel, Rat.add_comm, Rat.sub_add_cancel]
  cases truth <;>
    simpa [sumOver, labels, responseMass, wrong, Rat.add_zero, Rat.zero_add, Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
      using normalized

def matchCount (truth : Relation) (history : List Relation) : Nat :=
  history.countP fun answer => decide (answer = truth)

/-- The independent sequence likelihood equals the count formula in Lemma 4.1. -/
theorem likelihood_eq_counts (accuracy : Rat) (truth : Relation) (history : List Relation) :
    (history.map (responseMass accuracy truth)).prod =
      accuracy ^ matchCount truth history * ((1 - accuracy) / 3) ^ (history.length - matchCount truth history) := by
  induction history with
  | nil => simp [matchCount]
  | cons answer rest ih =>
    unfold matchCount at *
    rw [List.map_cons, List.prod_cons, ih, List.length_cons]
    have countBound : rest.countP (fun response => decide (response = truth)) ≤ rest.length :=
      List.countP_le_length
    by_cases correct : answer = truth
    · rw [List.countP_cons_of_pos (by simp [correct]), Nat.add_sub_add_right]
      simp only [responseMass, ite_eq_left correct, Rat.pow_succ]
      rw [← Rat.mul_assoc, Rat.mul_comm accuracy (_ ^ _)]
    · rw [List.countP_cons_of_neg (by simp [correct])]
      simp only [responseMass, ite_eq_right correct]
      have nextMismatch : rest.length + 1 - rest.countP (fun response => decide (response = truth)) =
          (rest.length - rest.countP (fun response => decide (response = truth))) + 1 := by omega
      rw [nextMismatch, Rat.pow_succ, ← Rat.mul_assoc, Rat.mul_comm ((1 - accuracy) / 3) (_ ^ _),
        Rat.mul_assoc, Rat.mul_comm ((1 - accuracy) / 3) (_ ^ _)]

def evidenceWeight (prior : Relation → Rat) (accuracy : Rat)
    (history : List Relation) (truth : Relation) : Rat :=
  prior truth * (history.map (responseMass accuracy truth)).prod

def posterior (prior : Relation → Rat) (accuracy : Rat) (history : List Relation)
    (truth : Relation) : Rat :=
  evidenceWeight prior accuracy history truth / sumOver labels (evidenceWeight prior accuracy history)

theorem posterior_normalized (prior : Relation → Rat) (accuracy : Rat) (history : List Relation)
    (positive : 0 < sumOver labels (evidenceWeight prior accuracy history)) :
    sumOver labels (posterior prior accuracy history) = 1 := by
  unfold posterior
  simp only [Rat.div_def, sum_mul_right]
  exact Rat.mul_inv_cancel _ (Rat.ne_of_gt positive)

/-- The answer mass for Algorithm 2 under its specified prior. -/
def priorPredictive (prior : Relation → Rat) (accuracy : Rat) (answer : Relation) : Rat :=
  sumOver labels fun truth => prior truth * responseMass accuracy truth answer

theorem prior_predictive_normalized (prior : Relation → Rat) (accuracy : Rat)
    (priorNormalized : sumOver labels prior = 1) :
    sumOver labels (priorPredictive prior accuracy) = 1 := by
  unfold priorPredictive
  rw [sum_swap labels labels]
  refine (sum_congr labels _ prior fun truth _ => ?_).trans priorNormalized
  rw [sum_mul_left, response_mass_normalized, Rat.mul_one]

def uniformPrior (_ : Relation) : Rat := 1 / 4

def exampleHistory : List Relation := [.forward, .forward, .backward]

theorem conflicting_feedback_example :
    labels.map (posterior uniformPrior (3 / 4) exampleHistory) =
      [1 / 92, 81 / 92, 9 / 92, 1 / 92] := by decide +kernel

/-- The four ways to relate two vertices occur in these proportions. -/
def fourGraphPrior : Relation → Rat
  | .none => 4 / 10
  | .forward => 1 / 10
  | .backward => 2 / 10
  | .bidirected => 3 / 10

def noEdgeFirstPrior : Relation → Rat
  | .none => 1 / 10
  | .forward => 2 / 10
  | .backward => 3 / 10
  | .bidirected => 4 / 10

theorem no_edge_feedback_example :
    labels.map (posterior noEdgeFirstPrior (7 / 10) [.none]) =
      [7 / 16, 2 / 16, 3 / 16, 4 / 16] := by decide +kernel

theorem four_graph_example :
    labels.map (posterior fourGraphPrior (7 / 10) [.forward]) =
      [4 / 16, 7 / 16, 2 / 16, 3 / 16] := by decide +kernel

/-- Candidate graphs put mass only on the two possible directed edges. -/
def twoGraphPrior : Relation → Rat
  | .forward => 1 / 5
  | .backward => 4 / 5
  | _ => 0

/-- Exact inputs to the entropy average after one forward answer. The
answer weights use the original prior, as specified in Algorithm 2. -/
theorem next_answer_example :
    labels.map (priorPredictive twoGraphPrior (7 / 10)) = [1 / 10, 11 / 50, 29 / 50, 1 / 10] ∧
    labels.map (fun answer => labels.map (posterior twoGraphPrior (7 / 10) [answer, .forward])) =
      [[0, 7 / 11, 4 / 11, 0], [0, 49 / 53, 4 / 53, 0],
       [0, 1 / 5, 4 / 5, 0], [0, 7 / 11, 4 / 11, 0]] := by decide +kernel

end

end OpenCausalScience.Papers.DaSilvaEtAl2026.ExpertFeedback
