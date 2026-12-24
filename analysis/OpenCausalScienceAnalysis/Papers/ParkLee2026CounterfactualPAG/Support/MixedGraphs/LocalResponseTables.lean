import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

/-!
The conditional response tables in Evidence Appendix D. This module proves
the local table identities and constructs the independent private candidate
roots. The coefficients and the observed sign configuration are parameters.
-/

namespace CtfLean.LocalResponseTables

open scoped BigOperators

section LocalTable

variable {K Response Basis Label : Type*}
variable [CommRing K] [Fintype Response] [Fintype Label]

def expectation (mass observable : Response → K) : K :=
  ∑ response, mass response * observable response

def adjustment (index : Label → Basis) (dual : Basis → Response → K)
    (coefficient sign : Label → K) (response : Response) : K :=
  ∑ label, coefficient label * dual (index label) response * sign label

def table (reference : Response → K) (index : Label → Basis) (dual : Basis → Response → K)
    (coefficient sign : Label → K) (response : Response) : K :=
  reference response * (1 + adjustment index dual coefficient sign response)

theorem expectation_expansion (reference : Response → K) (index : Label → Basis)
    (dual : Basis → Response → K) (coefficient sign : Label → K) (observable : Response → K) :
    expectation (table reference index dual coefficient sign) observable =
      expectation reference observable +
      ∑ label, coefficient label * sign label *
        expectation reference (fun response => observable response * dual (index label) response) := by
  unfold expectation table adjustment
  calc
    _ = ∑ response, (reference response * observable response +
          ∑ label, coefficient label * sign label *
            (reference response * (observable response * dual (index label) response))) := by
      apply Finset.sum_congr rfl
      intro response _
      simp only [mul_add, add_mul, mul_one, Finset.mul_sum, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro label _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp only [Finset.mul_sum]

theorem table_normalized (reference : Response → K) (index : Label → Basis)
    (dual : Basis → Response → K) (coefficient sign : Label → K)
    (reference_total : ∑ response, reference response = 1)
    (dual_centered : ∀ basis, expectation reference (dual basis) = 0) :
    ∑ response, table reference index dual coefficient sign response = 1 := by
  calc
    _ = expectation (table reference index dual coefficient sign) (fun _ => 1) := by simp [expectation]
    _ = 1 := by
      rw [expectation_expansion]
      simp [show expectation reference (fun _ => 1) = 1 by simpa [expectation] using reference_total,
        dual_centered]

theorem table_centered_dual_expectation [DecidableEq Basis]
    (reference : Response → K) (index : Label → Basis) (primal dual : Basis → Response → K)
    (coefficient sign : Label → K)
    (primal_centered : ∀ basis, expectation reference (primal basis) = 0)
    (dual_pairing : ∀ basis paired,
      expectation reference (fun response => primal basis response * dual paired response) =
        if basis = paired then 1 else 0)
    (basis : Basis) :
    expectation (table reference index dual coefficient sign) (primal basis) =
      ∑ label, if basis = index label then coefficient label * sign label else 0 := by
  rw [expectation_expansion, primal_centered, zero_add]
  apply Finset.sum_congr rfl
  intro label _
  rw [dual_pairing]
  split <;> simp

variable [LinearOrder K] [IsStrictOrderedRing K]

omit [Fintype Response] in
/-- A uniform absolute bound below one keeps every perturbed entry positive. -/
theorem table_positive (reference : Response → K) (index : Label → Basis)
    (dual : Basis → Response → K) (coefficient sign : Label → K)
    (reference_positive : ∀ response, 0 < reference response)
    (bounded_sign : ∀ label, |sign label| ≤ 1)
    (coefficient_bound : ∀ response, ∑ label, |coefficient label * dual (index label) response| < 1) :
    ∀ response, 0 < table reference index dual coefficient sign response := by
  intro response
  have bound : |adjustment index dual coefficient sign response| < 1 := by
    unfold adjustment
    refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
    refine lt_of_le_of_lt (Finset.sum_le_sum fun label _ => ?_) (coefficient_bound response)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (bounded_sign label)
  have bracket : 0 < 1 + adjustment index dual coefficient sign response := by
    have lower := (abs_lt.mp bound).1
    rw [add_comm]
    simpa using add_lt_add_left lower (1 : K)
  exact mul_pos (reference_positive response) bracket

end LocalTable

section CoefficientNeighborhood

variable {K Response Basis Label : Type*}
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype Response] [Fintype Label]

theorem exists_positive_coefficient_radius (index : Label → Basis) (dual : Basis → Response → K) :
    ∃ δ : K, 0 < δ ∧ ∀ coefficient : Label → K,
      (∀ label, |coefficient label| < δ) →
      ∀ response, ∑ label, |coefficient label * dual (index label) response| < 1 := by
  let load (response : Response) := ∑ label, |dual (index label) response|
  let total := ∑ response, load response
  have load_nonnegative (response : Response) : 0 ≤ load response :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have total_nonnegative : 0 ≤ total := Finset.sum_nonneg fun response _ => load_nonnegative response
  have larger : total < total + 1 := lt_add_of_pos_right _ zero_lt_one
  have denominator_positive : 0 < total + 1 := lt_of_le_of_lt total_nonnegative larger
  let δ := (1 : K) / (total + 1)
  have δpos : 0 < δ := div_pos zero_lt_one denominator_positive
  refine ⟨δ, δpos, ?_⟩
  intro coefficient small response
  have load_le_total : load response ≤ total :=
    Finset.single_le_sum (fun r _ => load_nonnegative r) (Finset.mem_univ response)
  calc
    (∑ label, |coefficient label * dual (index label) response|) ≤
        ∑ label, δ * |dual (index label) response| := by
      apply Finset.sum_le_sum
      intro label _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (small label).le (abs_nonneg _)
    _ = δ * load response := (Finset.mul_sum _ _ _).symm
    _ ≤ δ * total := mul_le_mul_of_nonneg_left load_le_total δpos.le
    _ < 1 := by
      have ratio : total / (total + 1) < 1 := (div_lt_one denominator_positive).mpr larger
      simpa only [δ, one_div, div_eq_mul_inv, one_mul, mul_comm (total + 1)⁻¹ total] using ratio

theorem exists_positive_tables_near_uniform (reference : Response → K) (index : Label → Basis)
    (dual : Basis → Response → K) (reference_positive : ∀ response, 0 < reference response) :
    ∃ δ : K, 0 < δ ∧ ∀ coefficient sign : Label → K,
      (∀ label, |coefficient label| < δ) → (∀ label, |sign label| ≤ 1) →
      ∀ response, 0 < table reference index dual coefficient sign response := by
  obtain ⟨δ, positive, bound⟩ := exists_positive_coefficient_radius index dual
  exact ⟨δ, positive, fun coefficient sign small bounded =>
    table_positive reference index dual coefficient sign reference_positive bounded (bound coefficient small)⟩

end CoefficientNeighborhood

section PrivateRoot

variable {K Config Response : Type*} [CommSemiring K]
variable [Fintype Config] [DecidableEq Config] [Fintype Response]

/-- The private root is a complete candidate table, with independent draws
at every possible incident-sign configuration. -/
def privateMass (conditional : Config → Response → K) (candidate : Config → Response) : K :=
  ∏ config, conditional config (candidate config)

theorem private_normalized (conditional : Config → Response → K)
    (normalized : ∀ config, ∑ response, conditional config response = 1) :
    ∑ candidate : Config → Response, privateMass conditional candidate = 1 := by
  classical
  unfold privateMass
  rw [← Fintype.prod_sum conditional]
  simp [normalized]

/-- The coordinate read at a fixed configuration has exactly its specified
conditional expectation when the private root is independent of the signs. -/
theorem private_lookup_expectation (conditional : Config → Response → K)
    (normalized : ∀ config, ∑ response, conditional config response = 1)
    (config : Config) (observable : Response → K) :
    ∑ candidate : Config → Response, privateMass conditional candidate * observable (candidate config) =
      ∑ response, conditional config response * observable response := by
  classical
  let factor (c : Config) (response : Response) :=
    conditional c response * (if c = config then observable response else 1)
  have group (candidate : Config → Response) :
      (∏ c, factor c (candidate c)) =
        privateMass conditional candidate * observable (candidate config) := by
    simp only [factor, privateMass, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  have coordinate (c : Config) :
      (∑ response, factor c response) =
        if c = config then (∑ response, conditional config response * observable response) else 1 := by
    by_cases eq : c = config
    · subst c
      simp [factor]
    · simp [factor, eq, normalized]
  calc
    _ = ∑ candidate : Config → Response, ∏ c, factor c (candidate c) := by simp only [group]
    _ = ∏ c, ∑ response, factor c response := (Fintype.prod_sum factor).symm
    _ = _ := by simp only [coordinate, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

end PrivateRoot

section IndependentPrivateRoots

variable {K Vertex : Type*} [CommSemiring K] [Fintype Vertex]
variable {Config Response : Vertex → Type*} [∀ v, Fintype (Config v)] [∀ v, Fintype (Response v)]
variable [DecidableEq Vertex] [∀ v, DecidableEq (Config v)]

def privateJointMass (conditional : (v : Vertex) → Config v → Response v → K)
    (candidate : (v : Vertex) → Config v → Response v) : K :=
  ∏ v, privateMass (conditional v) (candidate v)

theorem private_joint_normalized (conditional : (v : Vertex) → Config v → Response v → K)
    (normalized : ∀ v config, ∑ response, conditional v config response = 1) :
    ∑ candidate : (v : Vertex) → Config v → Response v, privateJointMass conditional candidate = 1 := by
  classical
  unfold privateJointMass
  rw [← Fintype.prod_sum (fun v => privateMass (conditional v))]
  simp [private_normalized, normalized]

/-- At fixed local sign configurations, the independently sampled private
root tables realize the specified product of conditional distributions. -/
theorem private_joint_lookup_expectation (conditional : (v : Vertex) → Config v → Response v → K)
    (normalized : ∀ v config, ∑ response, conditional v config response = 1)
    (config : (v : Vertex) → Config v) (observable : (v : Vertex) → Response v → K) :
    ∑ candidate : (v : Vertex) → Config v → Response v,
      privateJointMass conditional candidate * (∏ v, observable v (candidate v (config v))) =
      ∏ v, ∑ response, conditional v (config v) response * observable v response := by
  classical
  let factor (v : Vertex) (candidate : Config v → Response v) :=
    privateMass (conditional v) candidate * observable v (candidate (config v))
  calc
    _ = ∑ candidate : (v : Vertex) → Config v → Response v, ∏ v, factor v (candidate v) := by
      simp only [factor, privateJointMass, Finset.prod_mul_distrib]
    _ = ∏ v, ∑ candidate, factor v candidate := (Fintype.prod_sum factor).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro v _
      exact private_lookup_expectation (conditional v) (normalized v) (config v) (observable v)

/-- The actual law of the selected tuple, expressed as a sum of private
candidate masses over the fibers of the lookup operation. -/
theorem private_joint_lookup_atom (conditional : (v : Vertex) → Config v → Response v → K)
    (normalized : ∀ v config, ∑ response, conditional v config response = 1)
    (config : (v : Vertex) → Config v) (target : (v : Vertex) → Response v)
    [∀ v, DecidableEq (Response v)] :
    ∑ candidate : (v : Vertex) → Config v → Response v,
      (if ∀ v, candidate v (config v) = target v then privateJointMass conditional candidate else 0) =
      ∏ v, conditional v (config v) (target v) := by
  classical
  let indicator (v : Vertex) (r : Response v) : K := if r = target v then 1 else 0
  have product_indicator (candidate : (v : Vertex) → Config v → Response v) :
      (∏ v, indicator v (candidate v (config v))) =
        if ∀ v, candidate v (config v) = target v then 1 else 0 := by
    by_cases good : ∀ v, candidate v (config v) = target v
    · simp [indicator, good]
    · obtain ⟨v, bad⟩ := not_forall.mp good
      rw [ite_eq_right good]
      apply Finset.prod_eq_zero (Finset.mem_univ v)
      simp [indicator, bad]
  calc
    _ = ∑ candidate : (v : Vertex) → Config v → Response v,
        privateJointMass conditional candidate * (∏ v, indicator v (candidate v (config v))) := by
      simp only [product_indicator, mul_ite, mul_one, mul_zero]
    _ = ∏ v, ∑ response, conditional v (config v) response * indicator v response :=
      private_joint_lookup_expectation conditional normalized config indicator
    _ = _ := by simp only [indicator, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end IndependentPrivateRoots

section Positivity

variable {K Vertex SignState : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
variable [Fintype Vertex] [Fintype SignState]
variable {Config Response : Vertex → Type*}

/-- Averaging positive conditional tuple probabilities over a nonnegative
sign law with positive support somewhere gives strict full-tuple support. -/
theorem unconditional_tuple_positive (signMass : SignState → K)
    (conditional : (v : Vertex) → Config v → Response v → K)
    (incident : SignState → (v : Vertex) → Config v)
    (nonnegative : ∀ signs, 0 ≤ signMass signs) (some_positive : ∃ signs, 0 < signMass signs)
    (positive : ∀ v config response, 0 < conditional v config response)
    (response : (v : Vertex) → Response v) :
    0 < ∑ signs, signMass signs * ∏ v, conditional v (incident signs v) (response v) := by
  have positive_tuple (signs : SignState) : 0 < ∏ v, conditional v (incident signs v) (response v) :=
    Finset.prod_pos (fun v _ => positive v (incident signs v) (response v))
  apply Finset.sum_pos'
  · intro signs _
    exact mul_nonneg (nonnegative signs) (positive_tuple signs).le
  · obtain ⟨signs, hp⟩ := some_positive
    exact ⟨signs, Finset.mem_univ _, mul_pos hp (positive_tuple signs)⟩

end Positivity

#print axioms table_normalized
#print axioms table_centered_dual_expectation
#print axioms table_positive
#print axioms exists_positive_tables_near_uniform
#print axioms private_lookup_expectation
#print axioms private_joint_lookup_expectation
#print axioms private_joint_lookup_atom
#print axioms unconditional_tuple_positive

end CtfLean.LocalResponseTables
