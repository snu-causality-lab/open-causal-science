import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ResponseEventPolynomials
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PartitionAffineContraction
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ZeroSpecializationDegrees
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Derivatives of the local affine cumulant polynomial and specialization
to singleton means. -/

namespace CtfLean.BlockMomentDerivatives

open CompleteMomentLabels CombinatorialCumulants PartitionContraction
open AffinePartitionMoments PartitionAffineContraction ResponseEventPolynomials
open ZeroSpecializationDegrees MvPolynomial
open scoped BigOperators

variable {V : Type} [DecidableEq V] {Old New : V → Type}
variable [∀ v, Fintype (Old v)] {admissible : Finset V → Prop}

abbrev Polynomial (admissible : Finset V → Prop) (Old : V → Type) :=
  MvPolynomial (Label admissible Old) ℝ

noncomputable def meanSpecialize :
    Polynomial admissible Old →ₐ[ℝ] Polynomial admissible Old :=
  zeroSpecialize (fun key => key.1.val.card = 1)

omit [DecidableEq V] [∀ v, Fintype (Old v)] in
theorem meanSpecialize_C (c : ℝ) :
    meanSpecialize (admissible := admissible) (Old := Old) (C c) = C c :=
  bind₁_C_right _ c

omit [DecidableEq V] [∀ v, Fintype (Old v)] in
theorem meanSpecialize_X (i : Label admissible Old) :
    meanSpecialize (X i) = (if i.1.val.card = 1 then X i else 0 : Polynomial admissible Old) := by
  unfold meanSpecialize zeroSpecialize
  rw [bind₁_X_right]
  by_cases singleton : i.1.val.card = 1
  · rw [ite_eq_left singleton, ite_eq_left singleton]
  · rw [ite_eq_right singleton, ite_eq_right singleton]

noncomputable def blockPolynomial (coeff : ∀ v, New v → Option (Old v) → ℝ) :
    Family New (Polynomial admissible Old) :=
  contract (withConstant (zeroExtend X)) (fun v out opt => C (coeff v out opt))

def blockCoefficient (coeff : ∀ v, New v → Option (Old v) → ℝ) (B : Finset V)
    (requested : (v : ↥B) → New v.val) (selected : (v : ↥B) → Old v.val) : ℝ :=
  ∏ v : ↥B, coeff v.val (requested v) (some (selected v))

def blockConstant (coeff : ∀ v, New v → Option (Old v) → ℝ) (B : Finset V)
    (requested : (v : ↥B) → New v.val) : ℝ :=
  if B.card = 1 then ∏ v : ↥B, coeff v.val (requested v) none else 0

noncomputable def blockLinear (coeff : ∀ v, New v → Option (Old v) → ℝ)
    (B : Finset V) (requested : (v : ↥B) → New v.val) :
    Polynomial admissible Old := by
  classical
  exact if allowed : admissible B then
    ∑ selected : (v : ↥B) → Old v.val,
      C (blockCoefficient coeff B requested selected) * X (⟨⟨B, allowed⟩, selected⟩ : Label admissible Old)
  else 0

theorem blockPolynomial_eq (coeff : ∀ v, New v → Option (Old v) → ℝ)
    (B : Finset V) (requested : (v : ↥B) → New v.val) :
    blockPolynomial (admissible := admissible) coeff B requested =
      blockLinear coeff B requested + C (blockConstant coeff B requested) := by
  classical
  unfold blockPolynomial
  rw [contract_withConstant]
  unfold contract blockConstant blockLinear
  have constants : (if B.card = 1 then
      ∏ v : ↥B, C (σ := Label admissible Old) (coeff v.val (requested v) none) else 0) =
      C (if B.card = 1 then ∏ v : ↥B, coeff v.val (requested v) none else 0) := by
    split <;> simp only [map_prod, map_zero]
  rw [constants]
  congr 1
  by_cases allowed : admissible B
  · rw [dite_eq_left allowed]
    apply Finset.sum_congr rfl
    intro selected _
    simp only [zeroExtend, dite_eq_left allowed, blockCoefficient, map_prod]
    exact mul_comm _ _
  · rw [dite_eq_right allowed]
    simp only [zeroExtend, dite_eq_right allowed, zero_mul, Finset.sum_const_zero]

theorem pderiv_blockPolynomial_off (coeff : ∀ v, New v → Option (Old v) → ℝ)
    (B : Finset V) (requested : (v : ↥B) → New v.val)
    (i : Label admissible Old) (different : B ≠ i.1.val) :
    pderiv i (blockPolynomial coeff B requested) = 0 := by
  classical
  rw [blockPolynomial_eq]
  unfold blockLinear
  simp only [map_add, pderiv_C, add_zero]
  split
  · rename_i allowed
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro selected _
    have differentLabel : (⟨⟨B, allowed⟩, selected⟩ : Label admissible Old) ≠ i :=
      fun same => different (congrArg vertices same)
    rw [pderiv_C_mul, pderiv_X_of_ne differentLabel, mul_zero]
  · exact map_zero _

theorem pderiv_blockPolynomial_own (coeff : ∀ v, New v → Option (Old v) → ℝ)
    (i : Label admissible Old) (requested : (v : ↥i.1.val) → New v.val) :
    pderiv i (blockPolynomial coeff i.1.val requested) =
      C (blockCoefficient coeff i.1.val requested i.2) := by
  classical
  obtain ⟨B, target⟩ := i
  rw [blockPolynomial_eq]
  unfold blockLinear
  rw [dite_eq_left B.property, map_add, pderiv_C, add_zero, map_sum]
  rw [Finset.sum_eq_single target]
  · simp only [pderiv_C_mul, pderiv_X_self, mul_one]
  · intro other _ different
    have labelDifferent : (⟨B, other⟩ : Label admissible Old) ≠ ⟨B, target⟩ :=
      fun same => different (eq_of_heq (Sigma.mk.inj_iff.mp same).2)
    rw [pderiv_C_mul, pderiv_X_of_ne labelDifferent, mul_zero]
  · intro missing
    exact (missing (Finset.mem_univ _)).elim

theorem meanSpecialize_blockPolynomial_single (coeff : ∀ v, New v → Option (Old v) → ℝ)
    (B : Finset V) (requested : (v : ↥B) → New v.val) (singleton : B.card = 1) :
    meanSpecialize (blockPolynomial (admissible := admissible) coeff B requested) =
      blockPolynomial coeff B requested := by
  classical
  rw [blockPolynomial_eq]
  unfold blockLinear
  simp only [map_add, meanSpecialize_C]
  congr 1
  split
  · simp only [map_sum, map_mul, meanSpecialize_C, meanSpecialize_X, ite_eq_left singleton]
  · exact map_zero _

theorem meanSpecialize_blockPolynomial_nonsingle (coeff : ∀ v, New v → Option (Old v) → ℝ)
    (B : Finset V) (requested : (v : ↥B) → New v.val) (nonsingle : B.card ≠ 1) :
    meanSpecialize (blockPolynomial (admissible := admissible) coeff B requested) = 0 := by
  classical
  rw [blockPolynomial_eq]
  unfold blockLinear
  simp only [blockConstant, ite_eq_right nonsingle, map_zero, add_zero]
  split
  · simp only [map_sum, map_mul, meanSpecialize_C, meanSpecialize_X, ite_eq_right nonsingle, mul_zero,
      Finset.sum_const_zero]
  · exact map_zero _

/-- Regard the polynomial of each block of a partition as a common
function on subsets, using the same requested local outputs. -/
noncomputable def selectedBlock (coeff : ∀ v, New v → Option (Old v) → ℝ)
    (active : Finset V) (requested : (v : ↥active) → New v.val) (B : Finset V) :
    Polynomial admissible Old := by
  classical
  exact if subset : B ⊆ active then blockPolynomial coeff B (restrictIndices requested subset) else 0

theorem selectedBlock_of_subset (coeff : ∀ v, New v → Option (Old v) → ℝ)
    (active : Finset V) (requested : (v : ↥active) → New v.val) {B : Finset V} (subset : B ⊆ active) :
    selectedBlock (admissible := admissible) coeff active requested B =
      blockPolynomial coeff B (restrictIndices requested subset) :=
  dite_eq_left subset

variable [Fintype V]

theorem affineMomentPolynomial_as_blockSum (coeff : ∀ v, New v → Option (Old v) → ℝ)
    (active : Finset V) (requested : (v : ↥active) → New v.val) :
    affineMomentPolynomial (admissible := admissible) coeff active requested =
      (by classical exact
        ∑ p : Partition active, ∏ B ∈ p.val, selectedBlock coeff active requested B) := by
  classical
  unfold affineMomentPolynomial partitionMoment partProduct
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.prod_attach p.val (selectedBlock coeff active requested)]
  apply Finset.prod_congr rfl
  intro B _
  rw [selectedBlock_of_subset _ _ _ (part_subset p B)]
  rfl

#print axioms blockPolynomial_eq
#print axioms pderiv_blockPolynomial_off
#print axioms pderiv_blockPolynomial_own
#print axioms affineMomentPolynomial_as_blockSum

end CtfLean.BlockMomentDerivatives
