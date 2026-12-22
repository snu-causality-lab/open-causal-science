import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.FinitePerturbation
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.FiniteKernels.FiniteKernels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Finite full-DAG kernel smoothing preserves any specified strict
conditional-dependence determinant while giving all rows full support. -/

namespace NPAdjustment.JointPropensity.Smoothing

open SequentialAdjustment SequentialAdjustment.Graphical SequentialAdjustment.Coordinates
open scoped BigOperators Classical

variable {V : Type*} {D : V → Type*} {G : Arrow V}
variable [∀ v, Fintype (D v)]

noncomputable def smooth (K : FiniteKernels G D) (ρ : ∀ v, D v → ℝ)
    (normalized : ∀ v, ∑ a, ρ v a = 1) (ε : ℝ) : FiniteKernels G D where
  probability v row a := FinitePerturbation.mix ε (K.probability v row a) (ρ v a)
  parentLocal := by
    intro v x y agree
    simp only [K.parentLocal v x y agree]
  normalizes v row := FinitePerturbation.mixed_row_normalized
    (K.probability v row) (ρ v) (K.normalizes v row) (normalized v) ε

variable [Fintype V] [DecidableEq V]

noncomputable def eventMass (K : FiniteKernels G D) (event : Values D → Prop) : ℝ :=
  ∑ row, if event row then K.joint Finset.univ row else 0

private theorem continuous_eventMass (K : FiniteKernels G D) (ρ : ∀ v, D v → ℝ)
    (normalized : ∀ v, ∑ a, ρ v a = 1) (event : Values D → Prop) :
    Continuous (fun ε => eventMass (smooth K ρ normalized ε) event) := by
  unfold eventMass
  apply continuous_finsetSum
  intro row _
  by_cases he : event row
  · simp only [he, ite_true]
    exact FinitePerturbation.continuous_jointMass Finset.univ
      (fun v row => K.probability v row (row v)) (fun v row => ρ v (row v)) row
  · simpa only [he, ite_false] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))

private theorem eventMass_zero_parameter (K : FiniteKernels G D) (ρ : ∀ v, D v → ℝ)
    (normalized : ∀ v, ∑ a, ρ v a = 1) (event : Values D → Prop) :
    eventMass (smooth K ρ normalized 0) event = eventMass K event := by
  unfold eventMass
  apply Finset.sum_congr rfl
  intro row _
  by_cases h : event row
  · simp [h, FiniteKernels.joint, smooth, FinitePerturbation.mix]
  · simp [h]

/-- A nonzero determinant for four recorded events persists at a model with
strictly positive local kernels. The input model may have zero-probability
full rows and even deterministic local mechanisms. -/
theorem positive_model_with_determinant (K : FiniteKernels G D)
    (nonnegative : ∀ v row a, 0 ≤ K.probability v row a)
    (ρ : ∀ v, D v → ℝ) (normalized : ∀ v, ∑ a, ρ v a = 1)
    (positive : ∀ v a, 0 < ρ v a) (w x y z : Values D → Prop)
    (different : eventMass K w * eventMass K x ≠ eventMass K y * eventMass K z) :
    ∃ K' : FiniteKernels G D,
      (∀ v row a, 0 < K'.probability v row a) ∧
      eventMass K' w * eventMass K' x ≠ eventMass K' y * eventMass K' z := by
  let M := fun e ε => eventMass (smooth K ρ normalized ε) e
  let F := fun ε => M w ε * M x ε - M y ε * M z ε
  have cont : Continuous F :=
    ((continuous_eventMass K ρ normalized w).mul (continuous_eventMass K ρ normalized x)).sub
      ((continuous_eventMass K ρ normalized y).mul (continuous_eventMass K ρ normalized z))
  have atZero : F 0 ≠ 0 := by
    simpa only [F, M, eventMass_zero_parameter] using sub_ne_zero.mpr different
  obtain ⟨δ, δpos, hδ⟩ :=
    Metric.continuousAt_iff.mp cont.continuousAt |F 0| (abs_pos.mpr atZero)
  let ε : ℝ := min (δ / 2) (1 / 2)
  have epsPos : 0 < ε := lt_min (by linarith) (by norm_num)
  have epsLe : ε ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have epsLt : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have near : dist ε 0 < δ := by simpa [Real.dist_eq, abs_of_pos epsPos] using epsLt
  have Fnonzero : F ε ≠ 0 := by
    intro h
    have close := hδ near
    rw [h, Real.dist_eq, zero_sub, abs_neg] at close
    exact (lt_irrefl _ close)
  refine ⟨smooth K ρ normalized ε, ?_, ?_⟩
  · intro v row a
    exact FinitePerturbation.mixed_cell_positive epsPos epsLe (nonnegative v row a) (positive v a)
  · exact sub_ne_zero.mp Fnonzero

end NPAdjustment.JointPropensity.Smoothing

#print axioms NPAdjustment.JointPropensity.Smoothing.positive_model_with_determinant
