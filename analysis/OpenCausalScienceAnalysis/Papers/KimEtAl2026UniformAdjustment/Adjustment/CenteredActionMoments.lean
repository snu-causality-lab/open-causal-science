import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.ConditionalPropensity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace NPAdjustment

open MeasureTheory Filter
open scoped ENNReal

section
variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ]

omit mΩ in
theorem indicator_eq_mul_eventOne (s : Set Ω) (g : Ω → ℝ) :
    s.indicator g = g * eventOne s := by
  funext x
  by_cases hx : x ∈ s <;> simp [eventOne, hx, Pi.mul_apply]

/-- Translate treatment-weighted raw first/second moments into centered outcome
moments. This allows the influence-function and addition proofs to use the
same conditional moment definitions. -/
theorem centered_action_moments (_hm : m ≤ mΩ) {act : Set Ω}
    (hact : MeasurableSet act) {e y reg v : Ω → ℝ}
    (hy : MemLp y 2 μ) (hreg : MemLp reg 2 μ) (hregm : Measurable[m] reg)
    (hprop : μ[eventOne act | m] =ᵐ[μ] e)
    (hfirst : μ[act.indicator y | m] =ᵐ[μ] e * reg)
    (hsecond : μ[act.indicator (y ^ 2) | m] =ᵐ[μ] e * (v + reg ^ 2)) :
    (μ[act.indicator (y - reg) | m] =ᵐ[μ] (0 : Ω → ℝ)) ∧
    μ[act.indicator (fun x => (y x - reg x)^2) | m] =ᵐ[μ] e * v := by
  have hI : Integrable (eventOne act) μ := eventOne_integrable hact
  have hIyL : MemLp (act.indicator y) 2 μ := MemLp.indicator hact.nullMeasurableSet hy
  have hIy : Integrable (act.indicator y) μ := hIyL.integrable (by norm_num)
  have hIy2 : Integrable (act.indicator (y ^ 2)) μ := hy.integrable_sq.indicator hact
  have hregI : Integrable (reg * eventOne act) μ := by
    rw [← indicator_eq_mul_eventOne]
    exact (hreg.integrable (by norm_num)).indicator hact
  have hreg2I : Integrable ((reg ^ 2) * eventOne act) μ := by
    rw [← indicator_eq_mul_eventOne]
    exact hreg.integrable_sq.indicator hact
  have hp1 := condExp_mul_of_stronglyMeasurable_left hregm.stronglyMeasurable hregI hI
  have hp2 := condExp_mul_of_stronglyMeasurable_left
    (hregm.pow_const 2).stronglyMeasurable hreg2I hI
  constructor
  · have heq : act.indicator (y - reg) = act.indicator y - reg * eventOne act := by
      funext x
      by_cases hx : x ∈ act <;>
        simp [eventOne, hx, Pi.mul_apply, Pi.sub_apply]
    rw [heq]
    have hlin := condExp_sub hIy hregI m
    filter_upwards [hlin, hfirst, hp1, hprop] with x hl h1 hP he
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.zero_apply] at hl h1 hP ⊢
    rw [hl, h1, hP, he]
    ring
  · let cross := reg * act.indicator y
    have hcr : Integrable cross μ := hreg.integrable_mul hIyL
    have hcrExp := condExp_mul_of_stronglyMeasurable_left hregm.stronglyMeasurable hcr hIy
    let twice := (2 : ℝ) • cross
    have htwice : Integrable twice μ := hcr.const_mul 2
    have hscale := condExp_smul (2 : ℝ) cross m (μ := μ)
    have heq : act.indicator (fun x => (y x - reg x)^2) =
        act.indicator (y ^ 2) - twice + (reg ^ 2) * eventOne act := by
      funext x
      by_cases hx : x ∈ act
      · simp [twice, cross, eventOne, hx, Pi.mul_apply, Pi.add_apply, Pi.sub_apply,
          Pi.pow_apply, Pi.smul_apply, smul_eq_mul]; ring
      · simp [twice, cross, eventOne, hx, Pi.mul_apply, Pi.add_apply, Pi.sub_apply,
          Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    have hs := condExp_sub hIy2 htwice m
    have ha := condExp_add (hIy2.sub htwice) hreg2I m
    filter_upwards [ha, hs, hsecond, hfirst, hscale, hcrExp, hp2, hprop] with
      x hAdd hSub h2 h1 hScale hCross hP he
    change μ[twice | m] x = 2 * μ[cross | m] x at hScale
    change μ[cross | m] x = reg x * μ[act.indicator y | m] x at hCross
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] at hAdd hSub h2 h1 hP ⊢
    change μ[reg ^ 2 * eventOne act | m] x = reg x ^ 2 * μ[eventOne act | m] x at hP
    rw [hAdd, hSub, h2, hScale, hCross, h1, hP, he]
    ring

end

#print axioms centered_action_moments

end NPAdjustment
