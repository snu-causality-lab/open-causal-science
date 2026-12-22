import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointPropensityFinish
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointPropensitySmooth

/-! Identify the observed propensity determinant with four event masses
of the same finite DAG law. -/

namespace NPAdjustment.JointPropensity.Marginals

open SequentialAdjustment SequentialAdjustment.Coordinates SequentialAdjustment.Graphical
open NPAdjustment.JointPropensity.DAG
open scoped BigOperators Classical

variable {V : Type*} {D : V → Type*} {G : Arrow V}
variable [Fintype V] [DecidableEq V] [∀ v, Fintype (D v)]
variable {Z Extra A : Type*} [Fintype Z] [Fintype Extra] [Fintype A]

private theorem sumEventPartition {B : Type*} [Fintype B]
    (K : FiniteKernels G D) (partition : Values D → B) (event : Values D → Prop) :
    (∑ b, Smoothing.eventMass K (fun row => event row ∧ partition row = b)) =
      Smoothing.eventMass K event := by
  unfold Smoothing.eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : event x
  · simp [h]
  · simp [h]

omit [Fintype Z] [Fintype Extra] [Fintype A] in
private theorem cell_mass (K : FiniteKernels G D) (readZ : Values D → Z)
    (readD : Values D → Extra) (readA : Values D → A) (z : Z) (d : Extra) (a : A) :
    treatmentCovariateMass K (fun row => (readZ row, readD row, readA row)) z d a =
      Smoothing.eventMass K (fun row => readZ row = z ∧ readD row = d ∧ readA row = a) := by
  unfold treatmentCovariateMass Smoothing.eventMass
  apply Finset.sum_congr rfl
  intro row _
  by_cases holds : readZ row = z ∧ readD row = d ∧ readA row = a
  · have equal : (readZ row, readD row, readA row) = (z, d, a) := by
      simpa only [Prod.mk.injEq] using holds
    rw [ite_eq_left equal, ite_eq_left holds]
  · have different : (readZ row, readD row, readA row) ≠ (z, d, a) := by
      intro equal
      apply holds
      simpa only [Prod.mk.injEq] using equal
    rw [ite_eq_right different, ite_eq_right holds]

/-- A nonzero conditional-association determinant computed from full-DAG
event masses gives the corresponding nested-set propensity determinant. -/
theorem table_determinant (K : FiniteKernels G D) (acyclic : ∀ v, ¬ Directed G v v)
    (readZ : Values D → Z) (readD : Values D → Extra) (readA : Values D → A)
    (onto : Function.Surjective (fun row => (readZ row, readD row, readA row)))
    (positive : ∀ v row a, 0 < K.probability v row a) (x : Values D)
    (z : Z) (d : Extra) (a : A)
    (difference : Smoothing.eventMass K
      (fun row => readZ row = z ∧ readD row = d ∧ readA row = a) *
        Smoothing.eventMass K (fun row => readZ row = z) ≠
      Smoothing.eventMass K (fun row => readZ row = z ∧ readD row = d) *
        Smoothing.eventMass K (fun row => readZ row = z ∧ readA row = a)) :
    let law := tableOfKernels K acyclic (fun row => (readZ row, readD row, readA row)) onto positive x
    law.cell z d a * law.coarseMass z ≠ law.fineMass z d * (∑ k, law.cell z k a) := by
  let law := tableOfKernels K acyclic (fun row => (readZ row, readD row, readA row)) onto positive x
  have cell (j : Extra) (b : A) : law.cell z j b =
      Smoothing.eventMass K (fun row => readZ row = z ∧ readD row = j ∧ readA row = b) :=
    cell_mass K readZ readD readA z j b
  have fine (j : Extra) : law.fineMass z j =
      Smoothing.eventMass K (fun row => readZ row = z ∧ readD row = j) := by
    unfold TreatmentTable.fineMass
    simp_rw [cell j]
    have shape (b : A) : (fun row => readZ row = z ∧ readD row = j ∧ readA row = b) =
        fun row => (readZ row = z ∧ readD row = j) ∧ readA row = b := by
      funext row
      exact propext and_assoc.symm
    simp_rw [shape]
    exact sumEventPartition K readA (fun row => readZ row = z ∧ readD row = j)
  have coarse : law.coarseMass z = Smoothing.eventMass K (fun row => readZ row = z) := by
    unfold TreatmentTable.coarseMass
    simp_rw [fine]
    exact sumEventPartition K readD (fun row => readZ row = z)
  have perAction : (∑ j, law.cell z j a) =
      Smoothing.eventMass K (fun row => readZ row = z ∧ readA row = a) := by
    simp_rw [fun j => cell j a]
    have reorder (j : Extra) : (fun u => readZ u = z ∧ readD u = j ∧ readA u = a) =
        fun u => (readZ u = z ∧ readA u = a) ∧ readD u = j := by
      funext u
      exact propext ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩,
        fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩
    simp_rw [reorder]
    exact sumEventPartition K readD (fun row => readZ row = z ∧ readA row = a)
  change law.cell z d a * law.coarseMass z ≠ law.fineMass z d * (∑ k, law.cell z k a)
  rw [cell, coarse, fine, perAction]
  exact difference

omit [Fintype V] [∀ v, Fintype (D v)] in
/-- Three pairwise disjoint coordinate blocks have a surjective joint
readout from the full row space. -/
theorem disjoint_readout_onto (s t u : Finset V) (st : Disjoint s t) (su : Disjoint s u)
    (tu : Disjoint t u) (base : Values D) :
    Function.Surjective (fun row : Values D => ((fun v : s => row v.val),
      (fun v : t => row v.val), (fun v : u => row v.val))) := by
  rintro ⟨x, y, z⟩
  let row : Values D := fun v =>
    if h : v ∈ s then x ⟨v, h⟩ else if h : v ∈ t then y ⟨v, h⟩ else
      if h : v ∈ u then z ⟨v, h⟩ else base v
  refine ⟨row, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · funext v
    simp [row, v.property]
  · funext v
    have absent : v.val ∉ s := fun h => (Finset.disjoint_left.mp st h v.property)
    simp [row, absent, v.property]
  · funext v
    have absentS : v.val ∉ s := fun h => (Finset.disjoint_left.mp su h v.property)
    have absentT : v.val ∉ t := fun h => (Finset.disjoint_left.mp tu h v.property)
    simp [row, absentS, absentT, v.property]

end NPAdjustment.JointPropensity.Marginals

#print axioms NPAdjustment.JointPropensity.Marginals.table_determinant
#print axioms NPAdjustment.JointPropensity.Marginals.disjoint_readout_onto
