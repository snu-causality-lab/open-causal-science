import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LocalResponseTables
import Mathlib.Data.Fintype.Sigma
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.Basic

/-!
Choose non-pivot coefficients at a common small positive value and vary
the pivot coefficients to realize prescribed block products. This module
constructs an open box with positive conditional response tables.
-/

namespace CtfLean.BlockCoefficientBox

open CtfLean.LocalResponseTables
open scoped BigOperators

section Products

variable {K Vertex Label : Type*}
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq Vertex]

theorem small_coefficients_for_block_products (budget : K) (budget_positive : 0 < budget)
    (block : Label → Finset Vertex) (pivot : Label → Vertex)
    (pivot_in_block : ∀ key, pivot key ∈ block key) :
    ∃ radius : Label → K, (∀ key, 0 < radius key) ∧
      ∀ target : Label → K, (∀ key, |target key| < radius key) →
        ∃ coefficient : Vertex → Label → K,
          (∀ v key, |coefficient v key| < budget) ∧
          (∀ v key, v ∉ block key → coefficient v key = 0) ∧
          (∀ key, (∏ v ∈ block key, coefficient v key) = target key) := by
  let ε := budget / 2
  have εpos : 0 < ε := half_pos budget_positive
  have εsmall : ε < budget := half_lt_self_iff.mpr budget_positive
  let denominator (key : Label) := ε ^ ((block key).card - 1)
  have denominator_pos (key : Label) : 0 < denominator key := pow_pos εpos _
  refine ⟨fun key => ε * denominator key, fun key => mul_pos εpos (denominator_pos key), ?_⟩
  intro target inside
  let coefficient (v : Vertex) (key : Label) :=
    if v = pivot key then target key / denominator key else if v ∈ block key then ε else 0
  refine ⟨coefficient, ?_, ?_, ?_⟩
  · intro v key
    by_cases at_pivot : v = pivot key
    · simp only [coefficient, ite_eq_left at_pivot, abs_div, abs_of_pos (denominator_pos key)]
      have h := (div_lt_iff₀ (denominator_pos key)).mpr (inside key)
      exact lt_trans h εsmall
    · by_cases in_block : v ∈ block key
      · simpa only [coefficient, ite_eq_right at_pivot, ite_eq_left in_block, abs_of_pos εpos] using εsmall
      · simpa only [coefficient, ite_eq_right at_pivot, ite_eq_right in_block, abs_zero] using budget_positive
  · intro v key outside
    have not_pivot : v ≠ pivot key := fun same => outside (same.symm ▸ pivot_in_block key)
    simp only [coefficient, ite_eq_right not_pivot, ite_eq_right outside]
  · intro key
    have other_coefficients :
        (∏ v ∈ (block key).erase (pivot key), coefficient v key) = denominator key := by
      calc
        _ = ∏ _v ∈ (block key).erase (pivot key), ε := by
          apply Finset.prod_congr rfl
          intro v hv
          obtain ⟨not_pivot, in_block⟩ := Finset.mem_erase.mp hv
          simp only [coefficient, ite_eq_right not_pivot, ite_eq_left in_block]
        _ = _ := by simp [denominator, Finset.card_erase_of_mem (pivot_in_block key)]
    rw [← Finset.mul_prod_erase (block key) (fun v => coefficient v key) (pivot_in_block key),
      other_coefficients]
    simpa only [coefficient, ite_eq_left rfl] using
      div_mul_cancel₀ (target key) (ne_of_gt (denominator_pos key))

end Products

section OpenBox

variable {K Label : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def coordinateBox (radius : Label → K) : Set (Label → K) :=
  Set.pi Set.univ fun key => Set.Ioo (-radius key) (radius key)

theorem mem_coordinateBox (radius target : Label → K) :
    target ∈ coordinateBox radius ↔ ∀ key, |target key| < radius key := by
  simp [coordinateBox, Set.mem_pi, abs_lt]

omit [IsStrictOrderedRing K] in
theorem coordinateBox_open [TopologicalSpace K] [OrderTopology K] [Fintype Label]
    (radius : Label → K) : IsOpen (coordinateBox radius) :=
  isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)

theorem coordinateBox_contains_zero (radius : Label → K) (positive : ∀ key, 0 < radius key) :
    0 ∈ coordinateBox radius := by
  rw [mem_coordinateBox]
  intro key
  simpa using positive key

end OpenBox

section PositiveTables

variable {K Vertex Label : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [TopologicalSpace K] [OrderTopology K] [Fintype Label] [Fintype Vertex] [DecidableEq Vertex]
variable {Response Basis : Vertex → Type*} [∀ v, Fintype (Response v)]

/-- Every target in one open neighborhood of zero has a coefficient
representation with positive normalized conditional tables at all vertices,
uniformly in signs of absolute value at most one. -/
theorem open_box_with_positive_tables
    (block : Label → Finset Vertex) (pivot : Label → Vertex) (pivot_in_block : ∀ key, pivot key ∈ block key)
    (reference : (v : Vertex) → Response v → K) (index : (v : Vertex) → Label → Basis v)
    (dual : (v : Vertex) → Basis v → Response v → K)
    (reference_positive : ∀ v r, 0 < reference v r)
    (reference_total : ∀ v, ∑ r, reference v r = 1)
    (dual_centered : ∀ v basis, expectation (reference v) (dual v basis) = 0) :
    ∃ box : Set (Label → K), IsOpen box ∧ (0 : Label → K) ∈ box ∧
      ∀ target ∈ box, ∃ coefficient : Vertex → Label → K,
        (∀ v key, v ∉ block key → coefficient v key = 0) ∧
        (∀ key, (∏ v ∈ block key, coefficient v key) = target key) ∧
        (∀ v sign, (∑ r, table (reference v) (index v) (dual v) (coefficient v) sign r) = 1) ∧
        (∀ v sign, (∀ key, |sign key| ≤ 1) →
          ∀ r, 0 < table (reference v) (index v) (dual v) (coefficient v) sign r) := by
  let allDual (key : Label) (vr : Σ v, Response v) := dual vr.1 (index vr.1 key) vr.2
  obtain ⟨budget, positive, bound⟩ :=
    exists_positive_coefficient_radius (id : Label → Label) allDual
  obtain ⟨radius, radius_positive, represent⟩ :=
    small_coefficients_for_block_products budget positive block pivot pivot_in_block
  refine ⟨coordinateBox radius, coordinateBox_open radius, coordinateBox_contains_zero radius radius_positive, ?_⟩
  intro target inBox
  obtain ⟨coeff, small, zero_outside, product⟩ := represent target ((mem_coordinateBox radius target).mp inBox)
  refine ⟨coeff, zero_outside, product, ?_, ?_⟩
  · intro v signs
    exact table_normalized (reference v) (index v) (dual v) (coeff v) signs
      (reference_total v) (dual_centered v)
  · intro v signs signs_bounded
    apply table_positive (reference v) (index v) (dual v) (coeff v) signs
      (reference_positive v) signs_bounded
    intro r
    exact bound (coeff v) (small v) ⟨v, r⟩

end PositiveTables

#print axioms small_coefficients_for_block_products
#print axioms coordinateBox_open
#print axioms open_box_with_positive_tables

end CtfLean.BlockCoefficientBox
