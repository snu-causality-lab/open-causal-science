import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointPropensity
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointPropensityReset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! The strict finite-table comparison and the independent outcome replacement
use the same marginal of an actual finite DAG law. -/

namespace NPAdjustment.JointPropensity.DAG

open SequentialAdjustment SequentialAdjustment.Coordinates SequentialAdjustment.Graphical
open NPAdjustment.JointPropensity.Reset
open scoped BigOperators Classical

variable {V : Type*} {D : V → Type*} {G : Arrow V}
variable [Fintype V] [DecidableEq V] [∀ v, Fintype (D v)]
variable {Z Extra Action : Type*} [Fintype Z] [Fintype Extra] [Fintype Action]

noncomputable def treatmentCovariateMass (K : FiniteKernels G D)
    (read : Values D → Z × Extra × Action) (z : Z) (d : Extra) (a : Action) : ℝ :=
  ∑ row, if read row = (z, d, a) then K.joint Finset.univ row else 0

omit [Fintype Z] [Fintype Extra] [Fintype Action] in
/-- All recorded treatment/covariate cells are positive if every full row is
positive and the readout is onto. -/
theorem treatmentCovariateMass_pos (K : FiniteKernels G D)
    (read : Values D → Z × Extra × Action) (onto : Function.Surjective read)
    (positive : ∀ v row a, 0 < K.probability v row a) (z : Z) (d : Extra) (a : Action) :
    0 < treatmentCovariateMass K read z d a := by
  unfold treatmentCovariateMass
  have full (x : Values D) : 0 < K.joint Finset.univ x := by
    unfold FiniteKernels.joint
    exact Finset.prod_pos fun v _ => positive v x (x v)
  obtain ⟨row, recorded⟩ := onto (z, d, a)
  apply Finset.sum_pos'
  · intro r _
    split_ifs
    · exact (full r).le
    · exact le_rfl
  · exact ⟨row, Finset.mem_univ row, by simpa only [recorded, ite_true] using full row⟩

private theorem treatmentCovariateMass_total (K : FiniteKernels G D)
    (acyclic : ∀ v, ¬ Directed G v v) (read : Values D → Z × Extra × Action) (x : Values D) :
    ∑ z, ∑ d, ∑ a, treatmentCovariateMass K read z d a = 1 := by
  calc
    _ = ∑ r : Z × Extra × Action, ∑ row, if read row = r then K.joint Finset.univ row else 0 := by
      simp only [Fintype.sum_prod_type, treatmentCovariateMass]
    _ = ∑ row, K.joint Finset.univ row := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro row _
      simp
    _ = 1 := K.normalized_joint acyclic x

/-- The treatment and covariate table is the corresponding marginal of a
positive finite model with normalized Markov kernels. -/
noncomputable def tableOfKernels (K : FiniteKernels G D) (acyclic : ∀ v, ¬ Directed G v v)
    (read : Values D → Z × Extra × Action) (onto : Function.Surjective read)
    (positive : ∀ v row a, 0 < K.probability v row a) (x : Values D) :
    TreatmentTable Z Extra Action where
  cell := treatmentCovariateMass K read
  positive := treatmentCovariateMass_pos K read onto positive
  normalized := treatmentCovariateMass_total K acyclic read x

omit [Fintype Z] [Fintype Extra] [Fintype Action] in
/-- Raw cells of the reset DAG law agree with the independent product of the
original treatment/covariate marginal and the new outcome probability. -/
theorem reset_marginal_of_readout (K : FiniteKernels G D) (acyclic : ∀ v, ¬ Directed G v v)
    (read : Values D → Z × Extra × Action) (region : Finset V)
    (ancestral : Ancestral G (region : Set V)) (readLocal : Local region read)
    (outcome : V) (outside : outcome ∉ region) (q : D outcome → ℝ) (qtotal : ∑ b, q b = 1)
    (x : Values D) (z : Z) (d : Extra) (a : Action) (b : D outcome) :
    (∑ row, if read row = (z, d, a) ∧ row outcome = b then
        (independentOutcome K outcome q qtotal).joint Finset.univ row else 0) =
      treatmentCovariateMass K read z d a * q b := by
  let f : Values D → ℝ := fun row => if read row = (z, d, a) then 1 else 0
  let g : D outcome → ℝ := fun b' => if b' = b then 1 else 0
  have flocal : Local region f := by
    intro _ _ agree
    simp only [f, readLocal agree]
  have equality := independentOutcome_factor_expectation K outcome q qtotal acyclic
    region ancestral outside f flocal g x
  have observed : (∑ row, K.joint Finset.univ row * f row) = treatmentCovariateMass K read z d a := by
    unfold treatmentCovariateMass
    apply Finset.sum_congr rfl
    intro row _
    by_cases he : read row = (z, d, a) <;> simp [f, he]
  have outcomeMass : (∑ b', q b' * g b') = q b := by
    simp [g, mul_ite]
  rw [observed, outcomeMass] at equality
  rw [← equality]
  apply Finset.sum_congr rfl
  intro row _
  by_cases hr : read row = (z, d, a) <;> by_cases hb : row outcome = b <;> simp [f, g, hr, hb]

end NPAdjustment.JointPropensity.DAG

#print axioms NPAdjustment.JointPropensity.DAG.treatmentCovariateMass_pos
#print axioms NPAdjustment.JointPropensity.DAG.reset_marginal_of_readout
