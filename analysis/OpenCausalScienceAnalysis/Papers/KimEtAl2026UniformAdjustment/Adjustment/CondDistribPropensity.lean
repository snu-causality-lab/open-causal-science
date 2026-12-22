import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.ConditionalPropensity
import Mathlib.Probability.Kernel.CondDistrib

namespace NPAdjustment

open MeasureTheory Filter ProbabilityTheory

section
variable {Ω A C D : Type*} [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSpace D]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] [MeasurableSingletonClass A]
  {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The regular conditional treatment law's invariance under adding D implies
the Bochner event propensity invariance. The corresponding distribution-law
equality is supplied by mathlib's conditional-independence equivalence. -/
theorem common_propensity_of_condDistrib
    {treatment : Ω → A} {c : Ω → C} {d : Ω → D}
    (ht : Measurable treatment) (hc : Measurable c) (hd : Measurable d)
    (hLaw : condDistrib treatment (fun x => (c x, d x)) μ =ᵐ[μ.map (fun x => (c x, d x))]
      (condDistrib treatment c μ).prodMkRight D) (a : A) :
    μ[eventOne (treatment ⁻¹' {a}) | MeasurableSpace.comap (fun x => (c x, d x)) inferInstance]
      =ᵐ[μ] μ[eventOne (treatment ⁻¹' {a}) | MeasurableSpace.comap c inferInstance] := by
  have hcd : Measurable (fun x => (c x, d x)) := hc.prodMk hd
  have hHigh := condDistrib_ae_eq_condExp (μ := μ) hcd ht (measurableSet_singleton a)
  have hLow := condDistrib_ae_eq_condExp (μ := μ) hc ht (measurableSet_singleton a)
  have hpull := ae_of_ae_map hcd.aemeasurable hLaw
  refine hHigh.symm.trans ((?_ : _ =ᵐ[μ] _).trans hLow)
  filter_upwards [hpull] with x hx
  change (condDistrib treatment (fun x => (c x, d x)) μ (c x, d x)).real {a} =
    (condDistrib treatment c μ (c x)).real {a}
  rw [hx, Kernel.prodMkRight_apply]

end

#print axioms common_propensity_of_condDistrib

end NPAdjustment
