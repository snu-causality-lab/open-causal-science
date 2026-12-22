import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.ActionWeightedRawMoments

namespace NPAdjustment

open MeasureTheory Filter

section
variable {Ω : Type*} {coarse fine : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Conditional action-event factorization follows from equality of the fine
and coarse propensities. Along with the converse, this lets the addition
identity use either formulation of stochastic conditional independence. -/
theorem event_factorization_of_same_propensity (hcf : coarse ≤ fine) (hfm : fine ≤ mΩ)
    {act : Set Ω} (hact : MeasurableSet act)
    (hProp : μ[eventOne act | fine] =ᵐ[μ] μ[eventOne act | coarse])
    (s : Set Ω) (hs : MeasurableSet[fine] s) :
    μ[eventOne (act ∩ s) | coarse] =ᵐ[μ]
      μ[eventOne act | coarse] * μ[eventOne s | coarse] := by
  let e := μ[eventOne act | coarse]
  let j := eventOne s
  have he : Integrable e μ := integrable_condExp
  have hsM : MeasurableSet s := hfm s hs
  have hj : StronglyMeasurable[fine] j := stronglyMeasurable_const.indicator hs
  have hJ : Integrable j μ := eventOne_integrable hsM
  have hactI : eventOne (act ∩ s) = s.indicator (eventOne act) := by
    funext x
    by_cases ha : x ∈ act <;> by_cases hx : x ∈ s <;> simp [eventOne, ha, hx]
  have hPullFine : μ[eventOne (act ∩ s) | fine] =ᵐ[μ] e * j := by
    rw [hactI, indicator_eq_mul_eventOne]
    have hprod : Integrable (eventOne act * j) μ := by
      rw [← indicator_eq_mul_eventOne]
      exact (eventOne_integrable hact).indicator hsM
    have hPull := condExp_mul_of_stronglyMeasurable_right hj hprod (eventOne_integrable hact)
    refine hPull.trans ?_
    filter_upwards [hProp] with x hx
    change μ[eventOne act | fine] x * j x = e x * j x
    rw [hx]
  have heI : Integrable (e * j) μ := by
    rw [← indicator_eq_mul_eventOne]
    exact he.indicator hsM
  exact (condExp_condExp_of_le hcf hfm).symm.trans
    ((condExp_congr_ae hPullFine).trans
      (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp heI hJ))

end

#print axioms event_factorization_of_same_propensity

end NPAdjustment
