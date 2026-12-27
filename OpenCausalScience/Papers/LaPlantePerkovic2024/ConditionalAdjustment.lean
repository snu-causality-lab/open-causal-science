module
public import OpenCausalScience.Probability.FiniteMass

/-! # Supported conditional adjustment

The finite probability step in Definition 1 and Appendix D. The
conditional outcome exchange and invariance of the joint covariate
cells under treatment are separate premises. The graph criteria
for those premises are not assumed by the algebra.
Source: https://proceedings.mlr.press/v238/laplante24a/laplante24a.pdf
-/

namespace OpenCausalScience.Papers.LaPlantePerkovic2024.ConditionalAdjustment

open Probability.FiniteMass (mass sum_masses_of_partition)

@[expose] public section

private theorem sum_div {S : Type} (values : List S) (term : S → Rat) (denominator : Rat) :
    (values.map term).sum / denominator =
      (values.map fun s => term s / denominator).sum := by
  induction values with
  | nil => simp [Rat.div_def]
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons, Rat.div_def, Rat.add_mul] at ih ⊢
    rw [ih]

theorem conditional_adjustment {Ω S : Type} [DecidableEq S]
    (atoms : List Ω) (observational intervened : Ω → Rat)
    (y z : Ω → Bool) (covariate : Ω → S) (states : List S)
    (unique : states.Nodup) (exhaustive : ∀ unit ∈ atoms, covariate unit ∈ states)
    (obsOutcomeGivenTreatment : S → Rat)
    (supported : 0 < mass atoms observational z)
    (zInvariant : mass atoms intervened z = mass atoms observational z)
    (covariatesInvariant : ∀ s ∈ states,
      mass atoms intervened (fun unit => z unit && decide (covariate unit = s)) =
        mass atoms observational (fun unit => z unit && decide (covariate unit = s)))
    (outcomeExchange : ∀ s ∈ states,
      mass atoms intervened (fun unit => (y unit && z unit) && decide (covariate unit = s)) =
        obsOutcomeGivenTreatment s *
          mass atoms intervened (fun unit => z unit && decide (covariate unit = s))) :
    0 < mass atoms intervened z ∧
      mass atoms intervened (fun unit => y unit && z unit) / mass atoms intervened z =
        (states.map fun s => obsOutcomeGivenTreatment s *
          (mass atoms observational (fun unit => z unit && decide (covariate unit = s)) /
            mass atoms observational z)).sum := by
  refine ⟨zInvariant ▸ supported, ?_⟩
  rw [← sum_masses_of_partition states unique atoms intervened covariate exhaustive, zInvariant,
    sum_div]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s member
  rw [outcomeExchange s member, covariatesInvariant s member]
  simp only [Rat.div_def, Rat.mul_assoc]

end
end OpenCausalScience.Papers.LaPlantePerkovic2024.ConditionalAdjustment
