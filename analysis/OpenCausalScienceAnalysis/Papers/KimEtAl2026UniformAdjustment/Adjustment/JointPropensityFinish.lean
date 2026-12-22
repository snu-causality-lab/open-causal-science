import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointPropensityDAG

/-! From an observed conditional dependence determinant in a positive
finite DAG law to a strict adjusted variance witness in the same DAG. -/

namespace NPAdjustment.JointPropensity

open SequentialAdjustment SequentialAdjustment.Coordinates SequentialAdjustment.Graphical
open Reset DAG
open scoped BigOperators Classical

namespace TreatmentTable

variable {Z Extra A : Type*} [Fintype Z] [Fintype Extra] [Fintype A]

theorem propensity_diff_of_determinant (law : TreatmentTable Z Extra A)
    (z : Z) (d : Extra) (a : A)
    (determinant : law.cell z d a * law.coarseMass z ≠
      law.fineMass z d * (∑ k, law.cell z k a)) :
    law.finePropensity z d a ≠ law.coarsePropensity z a := by
  have fine (k : Extra) : 0 < law.fineMass z k := by
    unfold fineMass
    exact Finset.sum_pos' (fun b _ => (law.positive z k b).le)
      ⟨a, Finset.mem_univ a, law.positive z k a⟩
  have coarse : 0 < law.coarseMass z := by
    unfold coarseMass
    exact Finset.sum_pos' (fun k _ => (fine k).le) ⟨d, Finset.mem_univ d, fine d⟩
  intro same
  apply determinant
  have cross := (div_eq_div_iff (fine d).ne' coarse.ne').mp same
  simpa only [mul_comm (law.fineMass z d)] using cross

end TreatmentTable

variable {V : Type*} {D : V → Type*} {G : Arrow V}
variable [Fintype V] [DecidableEq V] [∀ v, Fintype (D v)]
variable {Z Extra A : Type*} [Fintype Z] [Fintype Extra] [Fintype A]

/-- A strictly dependent joint treatment cell of a positive finite Markov
law yields an actual positive kernel model with a strict nested-set
variance comparison. The witness replaces only the outcome mechanism. -/
theorem strict_after_outcome_reset
    (K : FiniteKernels G D) (acyclic : ∀ v, ¬ Directed G v v)
    (read : Values D → Z × Extra × A) (onto : Function.Surjective read)
    (positive : ∀ v row a, 0 < K.probability v row a)
    (region : Finset V) (ancestral : Ancestral G (region : Set V)) (readLocal : Local region read)
    (outcome : V) (outside : outcome ∉ region) (binary : D outcome ≃ Bool) (baseRow : Values D)
    (coeff : A → ℝ) (z : Z) (d : Extra) (a : A) (nonzero : coeff a ≠ 0)
    (determinant : let law := tableOfKernels K acyclic read onto positive baseRow
      law.cell z d a * law.coarseMass z ≠ law.fineMass z d * (∑ k, law.cell z k a)) :
    let law := tableOfKernels K acyclic read onto positive baseRow
    ∃ modified : FiniteKernels (noIncomingAt G outcome) D,
      (∀ v row a, 0 < modified.probability v row a) ∧
      (∀ z d a b, (∑ row, if read row = (z, d, a) ∧ row outcome = b then
          modified.joint Finset.univ row else 0) = law.fairOutcomeCell z d a (binary b)) ∧
      law.coarseVariance coeff < law.fineVariance coeff := by
  let q : D outcome → ℝ := fun _ => 1 / 2
  have normalizes : ∑ b, q b = 1 := by
    rw [← binary.symm.sum_comp q, Fintype.sum_bool]
    norm_num [q]
  have qpos (b : D outcome) : 0 < q b := by norm_num [q]
  let law := tableOfKernels K acyclic read onto positive baseRow
  let : Nonempty Extra := ⟨d⟩
  let : Nonempty A := ⟨a⟩
  refine ⟨independentOutcome K outcome q normalizes,
    independentOutcome_positive K outcome q normalizes positive qpos, ?_, ?_⟩
  · intro z' d' a' b
    rw [reset_marginal_of_readout K acyclic read region ancestral readLocal outcome outside q normalizes
      baseRow z' d' a' b]
    change treatmentCovariateMass K read z' d' a' * (1 / 2 : ℝ) =
      treatmentCovariateMass K read z' d' a' / 2
    ring
  · exact law.strict_propensity_defeat coeff z d a nonzero
      (law.propensity_diff_of_determinant z d a determinant)

end NPAdjustment.JointPropensity

#print axioms NPAdjustment.JointPropensity.TreatmentTable.propensity_diff_of_determinant
#print axioms NPAdjustment.JointPropensity.strict_after_outcome_reset
