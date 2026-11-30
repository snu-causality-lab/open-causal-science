module
public import OpenCausalScience.Papers.KarlssonEtAl2026.PseudoRisk

/-! Exact examples for Arno et al. (ICML 2026), Eq. (12) and Appendix E.4.
The cross-stratum soft label 3/5 corresponds to a positive logistic margin.
The residuals come from Eq. (15) with the true nuisances in a 1:1 trial. -/

namespace OpenCausalScience.Papers.ArnoEtAl2026.Clipping

@[expose] public section

open OpenCausalScience.Probability
open OpenCausalScience.Papers.KarlssonEtAl2026.PseudoRisk

def correctedLabel (soft kappa residualDifference : Rat) : Rat :=
  soft + (soft * (1 - soft) / kappa) * residualDifference

def clipLabel (label : Rat) : Rat :=
  if label < 0 then 0 else if 1 < label then 1 else label

/-- At the higher-effect stratum the treated outcome error is -1 or 4.
The control outcome and both outcomes in the other stratum are deterministic. -/
def treatedError (rare : Bool) : Rat :=
  if rare then 4 else -1

def errorLaw : FiniteLaw Bool where
  atoms := [false, true]
  weight rare := if rare then 1 / 5 else 4 / 5
  nonnegative rare _ := by cases rare <;> decide +kernel

/-- With the true outcome means and e = 1/2, the leading stratum's AIPW score
minus its CATE is twice the treated outcome error on treated rows. -/
def residualDifference (rare treated : Bool) : Rat :=
  pseudoOutcome (1 / 2) 0 (treatedError rare) 0 0 treated

def rawPairMean : Rat :=
  trialExpectation errorLaw (fun _ => 1 / 2) (fun rare treated =>
    correctedLabel (3 / 5) (1 / 2) (residualDifference rare treated))

def clippedPairMean : Rat :=
  trialExpectation errorLaw (fun _ => 1 / 2) (fun rare treated =>
    clipLabel (correctedLabel (3 / 5) (1 / 2) (residualDifference rare treated)))

/-- Clipping turns a positive conditional comparison into a negative one
despite known propensity and correct response means. -/
theorem clipping_reverses_pair :
    expectation errorLaw (fun _ => 1) = 1 ∧
    expectation errorLaw treatedError = 0 ∧
    trialExpectation errorLaw (fun _ => 1 / 2) residualDifference = 0 ∧
    rawPairMean = 3 / 5 ∧
    clippedPairMean = 2 / 5 ∧
    clippedPairMean < 1 / 2 ∧ 1 / 2 < rawPairMean := by
  decide +kernel

/-- Both ordered versions of the pair give complementary clipped labels.
The diagonal comparisons have fixed margin zero in pairwise logistic risk. -/
theorem clip_label_complement (label : Rat) :
    clipLabel (1 - label) = 1 - clipLabel label := by
  unfold clipLabel
  by_cases low : label < 0
  · have h₀ : ¬1 - label < 0 := by grind
    have h₁ : 1 < 1 - label := by grind
    simp [low, h₀, h₁]
    grind
  · by_cases high : 1 < label
    · have h : 1 - label < 0 := by grind
      simp [low, high, h]
      grind
    · have h₀ : ¬1 - label < 0 := by grind
      have h₁ : ¬1 < 1 - label := by grind
      simp [low, high, h₀, h₁]

/-- A validation score built with the same jointly misspecified propensity
and response regression can prefer the wrong order even on independent rows. -/
theorem shared_dr_score_can_reverse_order :
    let trueLower : Rat := 0
    let trueUpper : Rat := 1
    let pseudoLower := assignmentMean (1 / 2)
      (pseudoOutcome (1 / 4) 0 trueLower 0 (-2) false)
      (pseudoOutcome (1 / 4) 0 trueLower 0 (-2) true)
    let pseudoUpper := assignmentMean (1 / 2)
      (pseudoOutcome (1 / 4) 0 trueUpper 0 trueUpper false)
      (pseudoOutcome (1 / 4) 0 trueUpper 0 trueUpper true)
    trueLower < trueUpper ∧ pseudoUpper = 1 ∧ pseudoLower = 2 ∧ pseudoUpper < pseudoLower := by
  decide +kernel

end

end OpenCausalScience.Papers.ArnoEtAl2026.Clipping
