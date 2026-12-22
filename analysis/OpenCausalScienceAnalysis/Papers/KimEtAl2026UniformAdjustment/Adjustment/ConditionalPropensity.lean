import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Data.Fintype.BigOperators

namespace NPAdjustment

open MeasureTheory Filter
open scoped BigOperators

section
variable {Ω : Type*} {coarse fine : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ]

noncomputable def eventOne (s : Set Ω) : Ω → ℝ :=
  s.indicator (fun _ => 1)

theorem eventOne_integrable {s : Set Ω} (hs : MeasurableSet s) :
    Integrable (eventOne s) μ :=
  (integrable_const 1).indicator hs

/-- If the action event and every fine-measurable event factor conditionally
on the coarse sigma algebra, adding the fine covariates does not change the
propensity. The factorization is the event form of conditional independence
between the treatment and the fine covariates given the coarse covariates. -/
theorem condExp_event_same_of_factorization (hcf : coarse ≤ fine) (hfm : fine ≤ mΩ)
    {act : Set Ω} (hact : MeasurableSet act)
    (hFact : ∀ s : Set Ω, MeasurableSet[fine] s →
      μ[eventOne (act ∩ s) | coarse] =ᵐ[μ]
        μ[eventOne act | coarse] * μ[eventOne s | coarse]) :
    μ[eventOne act | fine] =ᵐ[μ] μ[eventOne act | coarse] := by
  let e := μ[eventOne act | coarse]
  have he : Integrable e μ := integrable_condExp
  have hme : StronglyMeasurable[coarse] e := stronglyMeasurable_condExp
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hfm (eventOne_integrable hact)
    (fun _ _ _ => he.integrableOn) ?_ (hme.mono hcf).aestronglyMeasurable
  intro s hs _
  have hsM : MeasurableSet s := hfm s hs
  have heI : e * eventOne s = s.indicator e := by
    funext x
    by_cases hx : x ∈ s <;> simp [eventOne, hx, Pi.mul_apply]
  have hactI : eventOne (act ∩ s) = s.indicator (eventOne act) := by
    funext x
    by_cases ha : x ∈ act <;> by_cases hx : x ∈ s <;> simp [eventOne, ha, hx]
  have hpull : μ[e * eventOne s | coarse] =ᵐ[μ] e * μ[eventOne s | coarse] :=
    condExp_mul_of_stronglyMeasurable_left hme
      (by rw [heI]; exact he.indicator hsM) (eventOne_integrable hsM)
  calc
    (∫ x in s, e x ∂μ) = ∫ x, (s.indicator e) x ∂μ :=
      (integral_indicator hsM).symm
    _ = ∫ x, (e * eventOne s) x ∂μ := by rw [heI]
    _ = ∫ x, μ[e * eventOne s | coarse] x ∂μ :=
      (integral_condExp (hcf.trans hfm)).symm
    _ = ∫ x, (e * μ[eventOne s | coarse]) x ∂μ := integral_congr_ae hpull
    _ = ∫ x, μ[eventOne (act ∩ s) | coarse] x ∂μ := integral_congr_ae (hFact s hs).symm
    _ = ∫ x, eventOne (act ∩ s) x ∂μ := integral_condExp (hcf.trans hfm)
    _ = ∫ x in s, eventOne act x ∂μ := by
      rw [hactI, integral_indicator hsM]

/-- The propensities of a finite-valued measurable treatment are normalized
almost everywhere. Strict positivity remains the paper's model assumption. -/
theorem finite_propensity_sum_one {A : Type*} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (hm : coarse ≤ mΩ)
    {treatment : Ω → A} (ht : Measurable treatment) :
    ∀ᵐ x ∂μ, ∑ a, μ[eventOne (treatment ⁻¹' {a}) | coarse] x = 1 := by
  classical
  let events := fun a : A => eventOne (treatment ⁻¹' {a})
  have hi : ∀ a, Integrable (events a) μ := fun a =>
    eventOne_integrable (ht (measurableSet_singleton a))
  have hsum : (∑ a, events a) = (fun _ => (1 : ℝ)) := by
    funext x
    simp [events, Finset.sum_apply, eventOne, Set.indicator_apply]
  have hce := condExp_finsetSum (s := Finset.univ) (f := events) (fun a _ => hi a) coarse
  rw [hsum, condExp_const hm] at hce
  filter_upwards [hce] with x hx
  simpa only [Finset.sum_apply, events] using hx.symm

end

#print axioms condExp_event_same_of_factorization
#print axioms finite_propensity_sum_one

end NPAdjustment
