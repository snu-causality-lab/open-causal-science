import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.OutcomeCondDistrib
import Mathlib.Probability.Independence.Conditional

namespace NPAdjustment

open MeasureTheory Filter ProbabilityTheory

section
variable {Ω A C D : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  [mC : MeasurableSpace C] [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] [MeasurableSingletonClass A]
  {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Under ordinary stochastic conditional independence, the treatment
propensity is the same before and after addition. -/
theorem common_propensity_of_condIndep
    {treatment : Ω → A} {c : Ω → C} {d : Ω → D}
    (ht : Measurable treatment) (hc : Measurable c) (hd : Measurable d)
    (hCI : CondIndepFun (MeasurableSpace.comap c mC) hc.comap_le d treatment μ) (a : A) :
    μ[eventOne (treatment ⁻¹' {a}) | MeasurableSpace.comap (fun x => (c x, d x)) inferInstance]
      =ᵐ[μ] μ[eventOne (treatment ⁻¹' {a}) | MeasurableSpace.comap c mC] :=
  common_propensity_of_condDistrib ht hc hd
    ((condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight ht hd hc).mp hCI) a

/-- For deletion take c to be the pair consisting of treatment and retained
covariates. This gives conditional mean or second-moment invariance, by
choosing moment to be the identity or the square. -/
theorem outcome_moment_same_of_condIndep
    {y : Ω → ℝ} {c : Ω → C} {d : Ω → D}
    (hy : Measurable y) (hc : Measurable c) (hd : Measurable d)
    (hCI : CondIndepFun (MeasurableSpace.comap c mC) hc.comap_le d y μ)
    {moment : ℝ → ℝ} (hm : StronglyMeasurable moment)
    (hi : Integrable (fun x => moment (y x)) μ) :
    μ[fun x => moment (y x) | MeasurableSpace.comap (fun x => (c x, d x)) inferInstance]
      =ᵐ[μ] μ[fun x => moment (y x) | MeasurableSpace.comap c mC] :=
  outcome_moment_same_of_condDistrib hy.aemeasurable hc hd
    ((condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hy hd hc).mp hCI) hm hi

end

#print axioms common_propensity_of_condIndep
#print axioms outcome_moment_same_of_condIndep

end NPAdjustment
