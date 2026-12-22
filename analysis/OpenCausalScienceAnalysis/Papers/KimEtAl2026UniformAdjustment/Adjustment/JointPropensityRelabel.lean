import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.FiniteKernels.FiniteKernels

/-! Coordinatewise changes of labels in an actual finite DAG kernel law. -/

namespace NPAdjustment.JointPropensity.Relabel

open SequentialAdjustment SequentialAdjustment.Coordinates SequentialAdjustment.Graphical
open scoped BigOperators Classical

variable {V : Type*} {D : V → Type*} {G : Arrow V} [∀ v, Fintype (D v)]

noncomputable def relabel (K : FiniteKernels G D) (e : ∀ v, D v ≃ D v) : FiniteKernels G D where
  probability v row a := K.probability v (fun u => (e u).symm (row u)) ((e v).symm a)
  parentLocal := by
    intro v x y agree
    have same := K.parentLocal v (fun u => (e u).symm (x u)) (fun u => (e u).symm (y u))
      (fun u arrow => congrArg (e u).symm (agree u arrow))
    funext a
    exact congrFun same ((e v).symm a)
  normalizes := by
    intro v row
    exact ((e v).symm.sum_comp (K.probability v (fun u => (e u).symm (row u)))).trans
      (K.normalizes v _)

theorem relabel_positive (K : FiniteKernels G D) (e : ∀ v, D v ≃ D v)
    (positive : ∀ v row a, 0 < K.probability v row a) (v : V) (row : Values D) (a : D v) :
    0 < (relabel K e).probability v row a := positive v _ _

/-- Re-labeling all local kernels moves the entire joint law by the same
coordinatewise equivalence, for every set of included factors. -/
theorem relabel_joint (K : FiniteKernels G D) (e : ∀ v, D v ≃ D v) (s : Finset V)
    (row : Values D) : (relabel K e).joint s ((Equiv.piCongrRight e) row) = K.joint s row := by
  have inverse : (fun v => (e v).symm (e v (row v))) = row := by
    funext v
    exact (e v).symm_apply_apply (row v)
  unfold FiniteKernels.joint
  apply Finset.prod_congr rfl
  intro v _
  change K.probability v (fun u => (e u).symm (e u (row u))) ((e v).symm (e v (row v))) = _
  rw [inverse, Equiv.symm_apply_apply]

/-- Every recorded event is carried to its image under the same coordinate
permutations, including treatment-cell events inside a joint propensity. -/
theorem relabel_event_mass [Fintype V] [DecidableEq V]
    (K : FiniteKernels G D) (e : ∀ v, D v ≃ D v) (event : Values D → Prop) :
    (∑ row, if event ((Equiv.piCongrRight e).symm row) then
      (relabel K e).joint Finset.univ row else 0) =
    ∑ row, if event row then K.joint Finset.univ row else 0 := by
  let p := Equiv.piCongrRight e
  calc
    _ = ∑ row, if event (p.symm (p row)) then (relabel K e).joint Finset.univ (p row) else 0 :=
      (p.sum_comp (fun row => if event (p.symm row) then
        (relabel K e).joint Finset.univ row else 0)).symm
    _ = _ := by simp [p, relabel_joint]

end NPAdjustment.JointPropensity.Relabel

#print axioms NPAdjustment.JointPropensity.Relabel.relabel_positive
#print axioms NPAdjustment.JointPropensity.Relabel.relabel_event_mass
