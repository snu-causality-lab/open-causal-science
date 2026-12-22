import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointFiniteMeasure
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-! A finite product of local positive weights realizes independent
coordinate noise under the measure used for the variance calculation. -/

namespace NPAdjustment.JointParity

open MeasureTheory ProbabilityTheory
open NPAdjustment.JointFiniteMeasure
open scoped BigOperators ENNReal

private theorem mass_singleton {T : Type*} [Fintype T] [MeasurableSpace T]
    [MeasurableSingletonClass T] (mass : Mass T) (u : T) :
    mass.measure {u} = ENNReal.ofReal (mass.prob u) := by
  rw [Mass.measure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [Mass.pmf]

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → Type*}
variable [∀ i, Fintype (N i)] [∀ i, Nonempty (N i)]
variable [∀ i, MeasurableSpace (N i)] [∀ i, MeasurableSingletonClass (N i)]

/-- The measure associated with a positive factored mass has mutually
independent coordinate projections. Normalizing the local weights
preserves the joint mass because the product of their sums is one. -/
theorem independent_of_product_mass (mass : Mass ((i : I) → N i))
    (weight : (i : I) → N i → ℝ) (positive : ∀ i u, 0 < weight i u)
    (factor : ∀ state, mass.prob state = ∏ i, weight i (state i)) :
    iIndepFun (fun i (state : (i : I) → N i) => state i) mass.measure := by
  classical
  let scale (i : I) : ℝ := ∑ u, weight i u
  have scale_pos (i : I) : 0 < scale i :=
    Finset.sum_pos' (fun u _ => (positive i u).le)
      ⟨Classical.choice inferInstance, Finset.mem_univ _, positive i _⟩
  have totalScale : (∏ i, scale i) = 1 := by
    unfold scale
    rw [Fintype.prod_sum]
    simpa only [← factor] using mass.total
  let marginal (i : I) : Mass (N i) :=
    ⟨fun u => weight i u / scale i, fun u => div_pos (positive i u) (scale_pos i), by
      rw [← Finset.sum_div, div_self (scale_pos i).ne']⟩
  let ν := fun i => (marginal i).measure
  let (i : I) : IsProbabilityMeasure (ν i) := by
    unfold ν
    infer_instance
  have point (state : (i : I) → N i) :
      mass.measure {state} = Measure.pi ν {state} := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top mass.measure {state}),
      ← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi ν) {state})]
    congr 1
    rw [mass_singleton, Measure.pi_singleton, ENNReal.toReal_prod,
      ENNReal.toReal_ofReal (mass.positive state).le]
    simp only [ν, mass_singleton, ENNReal.toReal_ofReal ((marginal _).positive _).le]
    change mass.prob state = ∏ i, weight i (state i) / scale i
    rw [Finset.prod_div_distrib, totalScale, div_one, factor]
  have law : mass.measure = Measure.pi ν := by
    apply Measure.ext
    intro s _
    let f := s.toFinite.toFinset
    have h : (f : Set ((i : I) → N i)) = s := Set.Finite.coe_toFinset _
    rw [← h, ← sum_measure_singleton, ← sum_measure_singleton]
    exact Finset.sum_congr rfl (fun u _ => point u)
  rw [law]
  exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)

end NPAdjustment.JointParity

#print axioms NPAdjustment.JointParity.independent_of_product_mass
