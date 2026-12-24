import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.WeightedPolynomialDegrees
import Mathlib.Order.Partition.Finpartition

/-! Binary polynomial factorization with vertex-wise degree at most one
splits the argument support into disjoint blocks. -/

namespace CtfLean.BinaryFactorSupport

open MvPolynomial WeightedPolynomialDegrees

section Polynomials

variable {I V K : Type*} [DecidableEq V] [Fintype V] [CommSemiring K]

noncomputable def argumentSupport (scope : I → Finset V) (p : MvPolynomial I K) : Finset V :=
  open Classical in Finset.univ.filter (fun v => 0 < p.weightedTotalDegree (argumentWeight scope v))

theorem mem_argumentSupport (scope : I → Finset V) (p : MvPolynomial I K) (v : V) :
    v ∈ argumentSupport scope p ↔ 0 < p.weightedTotalDegree (argumentWeight scope v) := by
  classical
  simp [argumentSupport]

theorem variable_scope_subset_argumentSupport (scope : I → Finset V) (p : MvPolynomial I K)
    {i : I} (used : i ∈ p.vars) : scope i ⊆ argumentSupport scope p := by
  intro v inScope
  exact (mem_argumentSupport scope p v).mpr (positive_degree_of_variable scope v used inScope)

theorem argumentSupport_mul [IsDomain K] (scope : I → Finset V) {p q : MvPolynomial I K}
    (pNonzero : p ≠ 0) (qNonzero : q ≠ 0) :
    argumentSupport scope (p * q) = argumentSupport scope p ∪ argumentSupport scope q := by
  ext v
  simp only [Finset.mem_union, mem_argumentSupport]
  rw [degree_mul_eq _ pNonzero qNonzero]
  omega

theorem argumentSupports_disjoint [IsDomain K] (scope : I → Finset V) {p q : MvPolynomial I K}
    (pNonzero : p ≠ 0) (qNonzero : q ≠ 0)
    (degree : ∀ v, (p * q).weightedTotalDegree (argumentWeight scope v) ≤ 1) :
    Disjoint (argumentSupport scope p) (argumentSupport scope q) := by
  apply Finset.disjoint_left.mpr
  intro v left right
  have hp := (mem_argumentSupport scope p v).mp left
  have hq := (mem_argumentSupport scope q v).mp right
  have bound := degree v
  rw [degree_mul_eq _ pNonzero qNonzero] at bound
  omega

theorem empty_argumentSupport_iff_vars (scope : I → Finset V) (nonemptyScope : ∀ i, (scope i).Nonempty)
    (p : MvPolynomial I K) :
    argumentSupport scope p = ∅ ↔ p.vars = ∅ := by
  constructor
  · intro empty
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i used
    obtain ⟨v, present⟩ := nonemptyScope i
    have positive := variable_scope_subset_argumentSupport scope p used present
    rw [empty] at positive
    exact Finset.notMem_empty v positive
  · intro empty
    have constant := vars_eq_empty_iff_eq_C.mp empty
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v present
    have positive := (mem_argumentSupport scope p v).mp present
    rw [constant, degree_C] at positive
    exact (Nat.lt_irrefl 0) positive

end Polynomials

theorem empty_argumentSupport_iff_isUnit {I V K : Type*} [DecidableEq V] [Fintype V] [Field K]
    (scope : I → Finset V) (nonemptyScope : ∀ i, (scope i).Nonempty)
    {p : MvPolynomial I K} (nonzero : p ≠ 0) :
    argumentSupport scope p = ∅ ↔ IsUnit p := by
  constructor
  · intro empty
    have constant := vars_eq_empty_iff_eq_C.mp
      ((empty_argumentSupport_iff_vars scope nonemptyScope p).mp empty)
    have coeffNonzero : p.coeff 0 ≠ 0 := by
      intro zero
      exact nonzero (constant.trans (zero ▸ map_zero C))
    rw [constant]
    exact (isUnit_iff_ne_zero.mpr coeffNonzero).map C
  · rintro ⟨unit, rfl⟩
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v present
    have positive := (mem_argumentSupport scope (unit : MvPolynomial I K) v).mp present
    have degree := degree_mul_eq (argumentWeight scope v) (Units.ne_zero unit)
      (Units.ne_zero (unit⁻¹))
    rw [unit.mul_inv, ← map_one C, degree_C] at degree
    omega

section Partitions

variable {V : Type*} [DecidableEq V]

def binaryPartition {active : Finset V} (left right : Finset V)
    (apart : Disjoint left right) (cover : left ∪ right = active)
    (leftNonempty : left.Nonempty) (rightNonempty : right.Nonempty) :
    Finpartition active where
  parts := {left, right}
  supIndep := by
    apply Finset.supIndep_iff_pairwiseDisjoint.mpr
    intro x hx y hy different
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (different rfl).elim
    · exact apart
    · exact apart.symm
    · exact (different rfl).elim
  sup_parts := by simpa only [Finset.sup_insert, Finset.sup_singleton, id_eq] using cover
  bot_notMem := by
    change (∅ : Finset V) ∉ ({left, right} : Finset (Finset V))
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
      And.intro (Finset.nonempty_iff_ne_empty.mp leftNonempty).symm
        (Finset.nonempty_iff_ne_empty.mp rightNonempty).symm

@[simp]
theorem binaryPartition_parts {active : Finset V} (left right : Finset V)
    (apart : Disjoint left right) (cover : left ∪ right = active)
    (leftNonempty : left.Nonempty) (rightNonempty : right.Nonempty) :
    (binaryPartition left right apart cover leftNonempty rightNonempty).parts = {left, right} :=
  rfl

omit [DecidableEq V] in
theorem binaryPartition_left_ne_right {left right : Finset V}
    (apart : Disjoint left right) (leftNonempty : left.Nonempty) : left ≠ right := by
  intro equal
  obtain ⟨v, inLeft⟩ := leftNonempty
  exact Finset.disjoint_left.mp apart inLeft (equal ▸ inLeft)

end Partitions

#print axioms variable_scope_subset_argumentSupport
#print axioms argumentSupport_mul
#print axioms argumentSupports_disjoint
#print axioms empty_argumentSupport_iff_isUnit
#print axioms binaryPartition

end CtfLean.BinaryFactorSupport
