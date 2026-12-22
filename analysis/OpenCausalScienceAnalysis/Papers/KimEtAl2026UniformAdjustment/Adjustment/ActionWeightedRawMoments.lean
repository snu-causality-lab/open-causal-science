import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.CenteredActionMoments

namespace NPAdjustment

open MeasureTheory Filter

section
variable {Ω A : Type*} {m joint : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ]
  [MeasurableSpace A] [MeasurableSingletonClass A]

/--
The action-weighted joint raw moment has conditional expectation equal to
propensity times the corresponding conditional moment: conditioning first on
treatment and covariates, the treatment indicator selects the given action.
-/
theorem action_weighted_raw_moment (hmj : m ≤ joint) (hjm : joint ≤ mΩ)
    {treatment : Ω → A} (ht : Measurable[joint] treatment)
    {raw : Ω → ℝ} (hr : Integrable raw μ) {field : A → Ω → ℝ}
    (hcond : μ[raw | joint] =ᵐ[μ] fun x => field (treatment x) x)
    (a : A) (hfa : Measurable[m] (field a)) (hfi : Integrable (field a) μ) :
    μ[(treatment ⁻¹' {a}).indicator raw | m] =ᵐ[μ]
      μ[eventOne (treatment ⁻¹' {a}) | m] * field a := by
  let act := treatment ⁻¹' {a}
  let i := eventOne act
  have haj : MeasurableSet[joint] act := ht (measurableSet_singleton a)
  have ham : MeasurableSet act := hjm act haj
  have hiJ : StronglyMeasurable[joint] i :=
    stronglyMeasurable_const.indicator haj
  have hiI : Integrable i μ := eventOne_integrable ham
  have hri : Integrable (i * raw) μ := by
    rw [mul_comm, ← indicator_eq_mul_eventOne]
    exact hr.indicator ham
  have hpre : μ[act.indicator raw | joint] =ᵐ[μ] field a * i := by
    rw [indicator_eq_mul_eventOne, mul_comm]
    have hpull := condExp_mul_of_stronglyMeasurable_left hiJ hri hr
    refine hpull.trans ?_
    filter_upwards [hcond] with x hx
    change i x * μ[raw | joint] x = field a x * i x
    rw [hx]
    by_cases ha : x ∈ act
    · have hta : treatment x = a := Set.mem_singleton_iff.mp ha
      rw [hta, mul_comm]
    · simp [i, eventOne, ha]
  have hfiI : Integrable (field a * i) μ := by
    rw [← indicator_eq_mul_eventOne]
    exact hfi.indicator ham
  have hExpectField : μ[field a * i | m] =ᵐ[μ] field a * μ[i | m] :=
    condExp_mul_of_stronglyMeasurable_left hfa.stronglyMeasurable hfiI hiI
  exact ((condExp_condExp_of_le hmj hjm).symm.trans
    ((condExp_congr_ae (m := m) hpre).trans hExpectField)).trans
      (EventuallyEq.of_eq (mul_comm _ _))

end

#print axioms action_weighted_raw_moment

end NPAdjustment
