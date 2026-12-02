module
public import OpenCausalScience.Probability.FiniteSummation

/-! de Aguas, Henckel, Pensar and Biele (UAI 2025), Proposition 4,
Equations (5)–(7), for finite rational probability kernels.
https://proceedings.mlr.press/v286/aguas25a.html -/

namespace OpenCausalScience.Papers.DeAguasEtAl2025.MissingnessPatternMixture

open Probability.FiniteSummation

@[expose] public section

variable {A R Y : Type} {L : R → Type}

/-- Each pattern r has its own adjustment covariate L_r. The fields record
probabilities conditional on the pattern and on the named response events.
Complete refers to R_Mr = 1. Shift adds the condition R_H = 0. -/
structure Kernels (A R Y : Type) (L : R → Type) where
  observedPattern : R → Rat
  intervenedPattern : A → R → Rat
  intervenedOutcome : A → R → Y → Rat
  intervenedCompleteOutcome : A → (r : R) → L r → Y → Rat
  intervenedShiftOutcome : A → (r : R) → L r → Y → Rat
  intervenedCompleteCovariate : A → (r : R) → L r → Rat
  observedCompleteCovariate : (r : R) → L r → Rat
  observedShiftOutcome : A → (r : R) → L r → Y → Rat

/-- The two invariances used from condition (ii), and the probability
equalities used from Rule 1 at (iii) and (iv) and Rule 2 at (v).
All listed conditional probabilities are taken on their required supports. -/
structure RecoveryPremises (k : Kernels A R Y L) (patterns : List R)
    (covariates : (r : R) → List (L r)) : Prop where
  patternInvariant : ∀ a r, r ∈ patterns → k.intervenedPattern a r = k.observedPattern r
  covariateInvariant : ∀ a r, r ∈ patterns → ∀ l ∈ covariates r,
    k.intervenedCompleteCovariate a r l = k.observedCompleteCovariate r l
  completeResponses : ∀ a r y, r ∈ patterns → k.intervenedOutcome a r y =
    sumOver (covariates r) (fun l =>
      k.intervenedCompleteCovariate a r l * k.intervenedCompleteOutcome a r l y)
  shiftResponses : ∀ a r, r ∈ patterns → ∀ l ∈ covariates r, ∀ y,
    k.intervenedCompleteOutcome a r l y = k.intervenedShiftOutcome a r l y
  actionObservation : ∀ a r, r ∈ patterns → ∀ l ∈ covariates r, ∀ y,
    k.intervenedShiftOutcome a r l y = k.observedShiftOutcome a r l y

variable (k : Kernels A R Y L) (patterns : List R) (covariates : (r : R) → List (L r))

/-- Total probability over the interventional missingness patterns. -/
def intervention (a : A) (y : Y) : Rat :=
  sumOver patterns (fun r => k.intervenedPattern a r * k.intervenedOutcome a r y)

def adjustedPattern (a : A) (r : R) (y : Y) : Rat :=
  sumOver (covariates r) (fun l => k.observedCompleteCovariate r l * k.observedShiftOutcome a r l y)

/-- The finite form of Equation (6), after the supplied do-calculus equalities. -/
theorem recover_pattern (h : RecoveryPremises k patterns covariates)
    (a : A) (r : R) (hr : r ∈ patterns) (y : Y) :
    k.intervenedOutcome a r y = adjustedPattern k covariates a r y := by
  rw [h.completeResponses a r y hr]
  apply sum_congr
  intro l hl
  rw [h.covariateInvariant a r hr l hl, h.shiftResponses a r hr l hl, h.actionObservation a r hr l hl]

/-- The finite form of Equation (5). -/
theorem recover_intervention (h : RecoveryPremises k patterns covariates) (a : A) (y : Y) :
    intervention k patterns a y =
      sumOver patterns (fun r => k.observedPattern r * adjustedPattern k covariates a r y) := by
  apply sum_congr
  intro r hr
  rw [h.patternInvariant a r hr, recover_pattern k patterns covariates h a r hr y]

variable (outcomes : List Y) (value : Y → Rat)

def adjustedMean (a : A) (r : R) : Rat :=
  sumOver (covariates r) (fun l => k.observedCompleteCovariate r l *
    sumOver outcomes (fun y => value y * k.observedShiftOutcome a r l y))

def interventionMean (a : A) : Rat :=
  sumOver outcomes (fun y => value y * intervention k patterns a y)

private theorem mean_adjusted_pattern (a : A) (r : R) :
    sumOver outcomes (fun y => value y * adjustedPattern k covariates a r y) =
      adjustedMean k covariates outcomes value a r := by
  unfold adjustedPattern adjustedMean
  simp only [← sum_mul_left]
  rw [sum_swap]
  apply sum_congr
  intro l _
  apply sum_congr
  intro y _
  grind

theorem recover_intervention_mean (h : RecoveryPremises k patterns covariates) (a : A) :
    interventionMean k patterns outcomes value a =
      sumOver patterns (fun r => k.observedPattern r * adjustedMean k covariates outcomes value a r) := by
  unfold interventionMean
  simp only [recover_intervention k patterns covariates h, ← sum_mul_left]
  rw [sum_swap]
  apply sum_congr
  intro r _
  rw [← mean_adjusted_pattern k covariates outcomes value a r, ← sum_mul_left]
  apply sum_congr
  intro y _
  grind

private theorem sum_sub (values : List R) (f g : R → Rat) :
    sumOver values f - sumOver values g = sumOver values (fun r => f r - g r) := by
  induction values with
  | nil =>
    change (0 : Rat) - 0 = 0
    decide +kernel
  | cons r rest ih =>
    change (f r + sumOver rest f) - (g r + sumOver rest g) =
      f r - g r + sumOver rest (fun r => f r - g r)
    rw [← ih]
    grind

/-- The finite form of Equation (7) for a treatment contrast. -/
theorem recover_nate (h : RecoveryPremises k patterns covariates) (treated untreated : A) :
    interventionMean k patterns outcomes value treated -
        interventionMean k patterns outcomes value untreated =
      sumOver patterns (fun r => k.observedPattern r *
        (adjustedMean k covariates outcomes value treated r -
          adjustedMean k covariates outcomes value untreated r)) := by
  rw [recover_intervention_mean k patterns covariates outcomes value h treated,
    recover_intervention_mean k patterns covariates outcomes value h untreated, sum_sub]
  apply sum_congr
  intro r _
  grind

end
end OpenCausalScience.Papers.DeAguasEtAl2025.MissingnessPatternMixture
