module
public import OpenCausalScience.Probability.ConditionalIndependence
public import OpenCausalScience.Graph.MixedSeparationExecutable

/-! # dcFCI compatibility scores from supplied posterior probabilities

Ribeiro and Heider, IEEE TPAMI 48(10), 2026, DOI 10.1109/TPAMI.2026.3694088.
Definition 2 of the accepted manuscript bounds the posterior mass of a
conjunction of CI hypotheses by their marginal posterior probabilities.
Example 1 uses the same bounds to compare the conflicting hypotheses in
Figure 2. The finite law here represents a posterior on the truth values
of the hypotheses. Neither estimation of those marginals nor candidate
PAG construction is required by the bound.

Source: https://doi.org/10.1109/TPAMI.2026.3694088
-/

namespace OpenCausalScience.Papers.RibeiroHeider2026.CompatibilityScore

open Probability

@[expose] public section

/-- A graphical prediction selects the posterior probability of either
conditional independence or its complement. -/
def hypothesisProbability (independent : Bool) (probIndependent : Rat) : Rat :=
  if independent then probIndependent else 1 - probIndependent

/-- Fréchet bounds using the sum of the failure probabilities and the
minimum success probability. An empty conjunction has mass one. -/
def frechetBounds (probs : List Rat) : Rat × Rat :=
  (max 0 (1 - (probs.map fun p => 1 - p).sum), probs.foldr min 1)

/-- The R package's score tuple for a valid candidate, given only the
posterior probabilities of hypotheses on which the candidates differ. -/
def comparisonScore (probs : List Rat) : Rat × Rat × Rat :=
  let (lower, upper) := frechetBounds probs
  let agreement := if probs.isEmpty then 1 else
    let squaredDeficits := (probs.map fun p => (1 - p) * (1 - p)).sum
    1 - squaredDeficits / (probs.length : Rat)
  (lower, agreement, upper)

variable {Ω : Type}

private theorem mass_and_or (law : FiniteLaw Ω) (a b : Ω → Bool) :
    law.mass (fun u => a u && b u) + law.mass (fun u => a u || b u) =
      law.mass a + law.mass b := by
  have head (r : Rat) (x y : Bool) :
      (if x && y then r else 0) + (if x || y then r else 0) =
        (if x then r else 0) + (if y then r else 0) := by
    cases x <;> cases y <;> simp [Rat.add_zero, Rat.zero_add]
  unfold FiniteLaw.mass FiniteMass.mass
  induction law.atoms with
  | nil => rfl
  | cons u rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hu := head (law.weight u) (a u) (b u)
      grind

private theorem intersection_deficit (law : FiniteLaw Ω)
    (normalized : law.mass (fun _ => true) = 1) (events : List (Ω → Bool)) :
    1 - law.mass (fun u => events.all (· u)) ≤
      (events.map fun a => 1 - law.mass a).sum := by
  induction events with
  | nil => simp [normalized, Rat.sub_self]
  | cons a events ih =>
      let b : Ω → Bool := fun u => events.all (· u)
      have unionBound : law.mass (fun u => a u || b u) ≤ 1 := by
        rw [← normalized]
        exact law.mass_mono fun _ _ _ => rfl
      have identity := mass_and_or law a b
      change 1 - law.mass (fun u => a u && b u) ≤
        1 - law.mass a + (events.map fun a => 1 - law.mass a).sum
      change 1 - law.mass b ≤ (events.map fun a => 1 - law.mass a).sum at ih
      grind

private theorem mass_all_le (law : FiniteLaw Ω)
    (normalized : law.mass (fun _ => true) = 1) (events : List (Ω → Bool)) :
    law.mass (fun u => events.all (· u)) ≤ (events.map law.mass).foldr min 1 := by
  induction events with
  | nil => simp [normalized]
  | cons a events ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [Rat.min_def]
      split
      · exact law.mass_mono fun u _ h => (Bool.and_eq_true_iff.mp h).1
      · exact Rat.le_trans (law.mass_mono fun u _ h => (Bool.and_eq_true_iff.mp h).2) ih

/-- Definition 2's interval contains the mass of the conjunction under
any normalized finite posterior, including dependent events. -/
theorem frechet_bounds_conjunction (law : FiniteLaw Ω)
    (normalized : law.mass (fun _ => true) = 1) (events : List (Ω → Bool)) :
    let probs := events.map law.mass
    let score := law.mass (fun u => events.all (· u))
    (frechetBounds probs).1 ≤ score ∧ score ≤ (frechetBounds probs).2 := by
  dsimp [frechetBounds]
  refine ⟨?_, mass_all_le law normalized events⟩
  have deficit := intersection_deficit law normalized events
  rw [List.map_map]
  change max 0 (1 - (events.map fun a => 1 - law.mass a).sum) ≤ _
  rw [Rat.max_def]
  split
  · grind
  · exact law.mass_nonnegative _

/-- Equation (7) reduces to the marginal score on the differing
hypotheses when the conjunction of the shared hypotheses has mass one. -/
theorem condition_on_certain_common (law : FiniteLaw Ω)
    (normalized : law.mass (fun _ => true) = 1) (shared differing : Ω → Bool)
    (certain : law.mass shared = 1) :
    law.mass (fun u => shared u && differing u) / law.mass shared = law.mass differing := by
  have unionBound : law.mass (fun u => shared u || differing u) ≤ 1 := by
    rw [← normalized]
    exact law.mass_mono fun _ _ _ => rfl
  have bothBound : law.mass (fun u => shared u && differing u) ≤ law.mass differing :=
    law.mass_mono fun _ _ h => (Bool.and_eq_true_iff.mp h).2
  have identity := mass_and_or law shared differing
  have invOne : (1 : Rat)⁻¹ = 1 := Rat.inv_eq_of_mul_eq_one (Rat.mul_one 1)
  rw [certain, Rat.div_def, invOne, Rat.mul_one]
  grind

/-- With no differing hypotheses, the comparison tuple is all ones. -/
theorem comparison_score_empty : comparisonScore [] = (1, 1, 1) := by
  decide +kernel

/-- Example 1, Figure 2(a,b) at order zero. Only the marginal
independence of B and X is in dispute. -/
theorem example_one_order_zero :
    frechetBounds [hypothesisProbability false (671 / 1000)] = (329 / 1000, 329 / 1000) ∧
    frechetBounds [hypothesisProbability true (671 / 1000)] = (671 / 1000, 671 / 1000) := by
  decide +kernel

/-- Example 1, Figure 2(c–e) at order one, treating the printed
three-decimal posterior probabilities as exact inputs for the replay. -/
theorem example_one_order_one :
    let xya := (hypothesisProbability · (388 / 1000))
    let ayx := (hypothesisProbability · (198 / 1000))
    frechetBounds [xya false, ayx false] = (414 / 1000, 612 / 1000) ∧
    frechetBounds [xya true, ayx false] = (190 / 1000, 388 / 1000) ∧
    frechetBounds [xya false, ayx true] = (0, 198 / 1000) := by
  decide +kernel

/-- Example 1, Figure 2(g,h) at order two. Only the independence of
X and Y given A and B is in dispute. -/
theorem example_one_order_two :
    frechetBounds [hypothesisProbability false (683 / 1000)] = (317 / 1000, 317 / 1000) ∧
    frechetBounds [hypothesisProbability true (683 / 1000)] = (683 / 1000, 683 / 1000) := by
  decide +kernel

/-- The observed graph in Figure 1(a), indexed by A, B, X, Y. -/
def figureOneEdge (u : Fin 4) (atU : Bool) (v : Fin 4) (atV : Bool) : Bool :=
  match u.val, v.val with
  | 2, 0 | 0, 3 | 1, 3 => !atU && atV
  | 0, 2 | 3, 0 | 3, 1 => atU && !atV
  | 0, 1 | 1, 0 => atU && atV
  | _, _ => false

def figureOneGraph : MixedGraph 4 where
  edge := figureOneEdge
  symmetric := by decide +kernel
  loop_free := by decide +kernel
  no_arrow_of_undirected := by
    intro u v _ _ undirected
    have noUndirected : ∀ a b, figureOneEdge a false b false = false := by decide +kernel
    rw [noUndirected] at undirected
    contradiction

structure TestPosterior where
  left : Fin 4
  right : Fin 4
  given : List (Fin 4)
  probIndependent : Rat

/-- All rows of arXiv v1 Table VIII, using the displayed independence
probability for each row and its complement for dependence. -/
def figureOneTests : List TestPosterior :=
  let a : Fin 4 := 0
  let b : Fin 4 := 1
  let x : Fin 4 := 2
  let y : Fin 4 := 3
  [⟨a, b, [], 178 / 10^14⟩, ⟨a, x, [], 0⟩, ⟨a, y, [], 366 / 10000⟩,
   ⟨b, x, [], 672 / 1000⟩, ⟨b, y, [], 0⟩, ⟨x, y, [], 105 / 1000⟩,
   ⟨a, b, [x], 187 / 10^15⟩, ⟨a, b, [y], 0⟩, ⟨a, x, [b], 0⟩,
   ⟨a, x, [y], 0⟩, ⟨a, y, [b], 302 / 10^14⟩, ⟨a, y, [x], 198 / 1000⟩,
   ⟨b, x, [a], 185 / 1000⟩, ⟨b, x, [y], 204 / 1000⟩, ⟨b, y, [a], 0⟩,
   ⟨b, y, [x], 0⟩, ⟨x, y, [a], 388 / 1000⟩, ⟨x, y, [b], 136 / 10000⟩,
   ⟨a, b, [x, y], 0⟩, ⟨a, x, [b, y], 0⟩, ⟨a, y, [b, x], 557 / 10^12⟩,
   ⟨b, x, [a, y], 368 / 1000⟩, ⟨b, y, [a, x], 0⟩, ⟨x, y, [a, b], 683 / 1000⟩]

def figureOneIndependent (test : TestPosterior) : Bool :=
  figureOneGraph.mSeparated (· == test.left) (· == test.right) test.given.contains

def figureOneScore : Rat × Rat :=
  frechetBounds (figureOneTests.map fun test =>
    hypothesisProbability (figureOneIndependent test) test.probIndependent)

set_option maxRecDepth 4096 in
/-- Figure 1(a) and arXiv v1 Appendix H. Among the 24 pairwise
relations, the graph separates only B and X unconditionally, and X and Y
given A and B. The straightforward score uses all 24 posteriors. -/
theorem figure_one_straightforward :
    (figureOneTests.filter figureOneIndependent).map (fun test =>
      (test.left, test.right, test.given)) = [(1, 2, []), (2, 3, [0, 1])] ∧
    figureOneScore = (0, 612 / 1000) := by
  constructor
  · cbv
  · cbv

end

end OpenCausalScience.Papers.RibeiroHeider2026.CompatibilityScore
