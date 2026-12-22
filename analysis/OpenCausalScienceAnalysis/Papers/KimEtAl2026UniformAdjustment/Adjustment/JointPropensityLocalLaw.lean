import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.DagRowFactorization
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.FiniteKernels.FiniteKernels

/-! Finite independent local noise gives a DAG kernel law. Event weights
computed by running the mechanisms are exactly event weights in that law. -/

namespace NPAdjustment.JointPropensity.LocalLaw

open CtfLean.WorldTerms NPAdjustment.FullDagRouting SequentialAdjustment
open scoped BigOperators Classical

variable {V : Type} {D U : V → Type} {g : Graph V}
variable [∀ v, Fintype (D v)] [∀ v, Fintype (U v)]

noncomputable def kernelsOfNoise (step : LocalStep g D U) (mass : ∀ v, U v → ℝ)
    (normalized : ∀ v, ∑ u, mass v u = 1) : FiniteKernels g.parent D where
  probability v row a := ∑ u, if step v u (fun p _ => row p) = a then mass v u else 0
  parentLocal := by
    intro v x y agree
    have same : (fun p (h : g.parent p v) => x p) = fun p h => y p :=
      funext (fun p => funext (fun h => agree p h))
    funext a
    simp only [same]
  normalizes v row := (local_transition_total (step v · (fun p _ => row p)) (mass v)).trans (normalized v)

variable [Fintype V] [DecidableEq V]

/-- Passing to a finite observational event combines the point-row
factorization theorem with summation over the output rows. -/
theorem event_mass_eq_kernel_joint (step : LocalStep g D U) (mass : ∀ v, U v → ℝ)
    (normalized : ∀ v, ∑ u, mass v u = 1) (event : Valuation D → Prop) :
    (∑ noise : (v : V) → U v, if event (runHard (localStepModel step) noise (fun _ => none))
      then ∏ v, mass v (noise v) else 0) =
      ∑ row, if event row then (kernelsOfNoise step mass normalized).joint Finset.univ row else 0 := by
  classical
  let eval := fun noise => runHard (localStepModel step) noise (fun _ => none)
  let w := fun noise : (v : V) → U v => ∏ v, mass v (noise v)
  have rowMass (row : Valuation D) :
      (∑ noise, if eval noise = row then w noise else 0) =
        (kernelsOfNoise step mass normalized).joint Finset.univ row := by
    change (∑ noise : (v : V) → U v,
      if runHard (localStepModel step) noise (fun _ => none) = row then ∏ v, mass v (noise v) else 0)
      = _
    rw [independent_noise_factorizes step mass (fun _ => none) row]
    rfl
  calc
    _ = ∑ noise, ∑ row, if eval noise = row then (if event row then w noise else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro noise _
      simp [eval, w]
    _ = ∑ row, ∑ noise, if eval noise = row then (if event row then w noise else 0) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro row _
      by_cases h : event row
      · simpa only [h, ite_true] using rowMass row
      · simp [h]

end NPAdjustment.JointPropensity.LocalLaw

#print axioms NPAdjustment.JointPropensity.LocalLaw.event_mass_eq_kernel_joint
