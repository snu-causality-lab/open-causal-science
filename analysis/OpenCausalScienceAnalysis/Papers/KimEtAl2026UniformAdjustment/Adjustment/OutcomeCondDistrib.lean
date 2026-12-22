import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.CondDistribPropensity

namespace NPAdjustment

open MeasureTheory Filter ProbabilityTheory

section
variable {Ω C D : Type*} [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSpace D]
  {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Equality of the fine and coarse regular conditional outcome laws gives
equality of conditional outcome moments on the original probability space. -/
theorem outcome_moment_same_of_condDistrib
    {y : Ω → ℝ} {c : Ω → C} {d : Ω → D}
    (hy : AEMeasurable y μ) (hc : Measurable c) (hd : Measurable d)
    (hLaw : condDistrib y (fun x => (c x, d x)) μ =ᵐ[μ.map (fun x => (c x, d x))]
      (condDistrib y c μ).prodMkRight D)
    {moment : ℝ → ℝ} (hm : StronglyMeasurable moment)
    (hi : Integrable (fun x => moment (y x)) μ) :
    μ[fun x => moment (y x) | MeasurableSpace.comap (fun x => (c x, d x)) inferInstance]
      =ᵐ[μ] μ[fun x => moment (y x) | MeasurableSpace.comap c inferInstance] := by
  have hcd : Measurable (fun x => (c x, d x)) := hc.prodMk hd
  have hHigh := condExp_ae_eq_integral_condDistrib hcd hy hm hi
  have hLow := condExp_ae_eq_integral_condDistrib hc hy hm hi
  have hpull := ae_of_ae_map hcd.aemeasurable hLaw
  refine hHigh.trans ((?_ : _ =ᵐ[μ] _).trans hLow.symm)
  filter_upwards [hpull] with x hx
  change (∫ v, moment v ∂condDistrib y (fun u => (c u, d u)) μ (c x, d x)) =
    ∫ v, moment v ∂condDistrib y c μ (c x)
  rw [hx, Kernel.prodMkRight_apply]

end

#print axioms outcome_moment_same_of_condDistrib

end NPAdjustment
