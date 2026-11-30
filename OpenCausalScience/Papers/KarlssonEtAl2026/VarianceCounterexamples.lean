module
public import OpenCausalScience.Papers.KarlssonEtAl2026.PseudoRisk

/-! Two exact finite trials. The stratified trial falsifies Lemma 1's
printed bound. The balanced trial tests the implication from a smaller
cross-term variance to smaller expected squared PEHE after selection. -/

namespace OpenCausalScience.Papers.KarlssonEtAl2026.VarianceCounterexamples

@[expose] public section

open OpenCausalScience.Probability
open OpenCausalScience.Papers.KarlssonEtAl2026.PseudoRisk

def binaryLaw (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1) : FiniteLaw Bool where
  atoms := [false, true]
  weight b := if b then p else 1 - p
  nonnegative b _ := by cases b <;> simp <;> grind

def stratifiedLaw : FiniteLaw Bool :=
  binaryLaw (1 / 4) (by decide +kernel) (by decide +kernel)

/-- The rare stratum is true. Both potential outcomes are zero. -/
def stratifiedPropensity (rare : Bool) : Rat :=
  if rare then 1 / 4 else 3 / 4

def stratifiedNuisance (rare treated : Bool) : Rat :=
  if rare && treated then 1 else 0

def stratifiedCrossTerm (rare treated : Bool) : Rat :=
  -- The CATE is zero and the candidate is one on both strata.
  crossTerm (stratifiedPropensity rare) 0 0 0 (stratifiedNuisance rare true) 0 1 treated

def trialArmProbability (rare treated : Bool) : Rat :=
  if treated then stratifiedPropensity rare else 1 - stratifiedPropensity rare

/-- The printed L_a conditions on trial assignment to arm a. -/
def armResidualRisk (treated : Bool) : Rat :=
  expectation stratifiedLaw (fun rare => trialArmProbability rare treated *
    (trialArmProbability rare (!treated) / trialArmProbability rare treated) *
      (0 - stratifiedNuisance rare treated) ^ 2) /
    expectation stratifiedLaw (fun rare => trialArmProbability rare treated)

theorem stratified_design :
    expectation stratifiedLaw (fun _ => 1) = 1 ∧
      ∀ rare, 0 < stratifiedPropensity rare ∧ stratifiedPropensity rare < 1 := by
  refine ⟨by decide +kernel, fun rare => ?_⟩
  cases rare <;> decide +kernel

/-- Lemma 1 has C = 1 and irreducible variance zero in this trial. -/
theorem printed_bound_counterexample :
    trialExpectation stratifiedLaw stratifiedPropensity stratifiedCrossTerm = 0 ∧
    trialVariance stratifiedLaw stratifiedPropensity stratifiedCrossTerm = 3 / 4 ∧
    armResidualRisk false = 0 ∧ armResidualRisk true = 3 / 10 ∧
    2 * (armResidualRisk false + armResidualRisk true) <
      trialVariance stratifiedLaw stratifiedPropensity stratifiedCrossTerm := by
  decide +kernel

def balancedLaw : FiniteLaw Bool :=
  binaryLaw (1 / 5) (by decide +kernel) (by decide +kernel)

def balancedPropensity (_ : Bool) : Rat := 1 / 2

def balancedOutcome (high : Bool) : Rat := if high then 2 / 5 else 0

def balancedScore (m : Rat) (high treated : Bool) : Rat :=
  pseudoOutcome (balancedPropensity high) (balancedOutcome high) (balancedOutcome high) m m treated

/-- With one trial observation, minimize squared pseudo-loss over {0,1}.
Ties select zero. -/
def binaryErm (score : Rat) : Rat :=
  if (score - 1) ^ 2 < score ^ 2 then 1 else 0

theorem binary_erm_in_class (score : Rat) :
    binaryErm score = 0 ∨ binaryErm score = 1 := by
  unfold binaryErm
  split <;> simp

theorem binary_erm_loss_le (score f : Rat) (candidate : f = 0 ∨ f = 1) :
    (score - binaryErm score) ^ 2 ≤ (score - f) ^ 2 := by
  rcases candidate with rfl | rfl <;> unfold binaryErm <;> split <;> grind

def balancedExpectedPehe (m : Rat) : Rat :=
  trialExpectation balancedLaw balancedPropensity (fun high treated =>
    (binaryErm (balancedScore m high treated) - 0) ^ 2)

theorem balanced_design :
    expectation balancedLaw (fun _ => 1) = 1 ∧
    expectation balancedLaw balancedOutcome = 2 / 25 := by
  decide +kernel

/-- For the fixed candidate one, the paper's epsilon equals the negative score.
The variance comparison and the ERM comparison use the same randomized law. -/
theorem lower_variance_higher_expected_pehe :
    trialExpectation balancedLaw balancedPropensity (fun u a => -balancedScore (1 / 5) u a) = 0 ∧
    trialExpectation balancedLaw balancedPropensity (fun u a => -balancedScore (2 / 25) u a) = 0 ∧
    trialVariance balancedLaw balancedPropensity (fun u a => -balancedScore (1 / 5) u a) = 4 / 25 ∧
    trialVariance balancedLaw balancedPropensity (fun u a => -balancedScore (2 / 25) u a) = 64 / 625 ∧
    trialVariance balancedLaw balancedPropensity (fun u a => -balancedScore (2 / 25) u a) <
      trialVariance balancedLaw balancedPropensity (fun u a => -balancedScore (1 / 5) u a) ∧
    balancedExpectedPehe (1 / 5) = 0 ∧ balancedExpectedPehe (2 / 25) = 1 / 10 ∧
    balancedExpectedPehe (1 / 5) < balancedExpectedPehe (2 / 25) := by
  decide +kernel

end

end OpenCausalScience.Papers.KarlssonEtAl2026.VarianceCounterexamples
