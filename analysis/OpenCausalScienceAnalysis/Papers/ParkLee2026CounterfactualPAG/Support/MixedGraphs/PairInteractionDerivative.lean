import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.BlockMomentDerivatives
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.DistinguishedPartition
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ControlledRowCumulants

/-! At singleton specialization, the pair derivative and the two singleton
derivatives leave the same product over all other vertices. -/

namespace CtfLean.PairInteractionDerivative

open CompleteMomentLabels CombinatorialCumulants
open SingletonPartitionExtension DistinguishedPartition
open ResponseEventPolynomials BlockMomentDerivatives MvPolynomial
open scoped BigOperators

variable {V : Type} [DecidableEq V] {Old New : V → Type}
variable [∀ v, Fintype (Old v)] {admissible : Finset V → Prop}

def singletonKey (admitSingleton : ∀ v : V, admissible {v}) (pair : Label admissible Old)
    (x : ↥pair.1.val) : Label admissible Old :=
  ⟨⟨{x.val}, admitSingleton x.val⟩,
    restrictIndices pair.2 (Finset.singleton_subset_iff.mpr x.property)⟩

private theorem pderiv_selected_off (coeff : ∀ v, New v → Option (Old v) → ℝ)
    (active : Finset V) (requested : (v : ↥active) → New v.val)
    (i : Label admissible Old) (B : Finset V) (different : B ≠ i.1.val) :
    pderiv i (selectedBlock coeff active requested B) = 0 := by
  classical
  by_cases within : B ⊆ active
  · rw [selectedBlock_of_subset _ _ _ within]
    exact pderiv_blockPolynomial_off _ _ _ _ different
  · simp only [selectedBlock, dite_eq_right within, map_zero]

private theorem pderiv_selected_own (coeff : ∀ v, New v → Option (Old v) → ℝ)
    (active : Finset V) (requested : (v : ↥active) → New v.val)
    (i : Label admissible Old) (within : i.1.val ⊆ active) :
    pderiv i (selectedBlock coeff active requested i.1.val) =
      C (blockCoefficient coeff i.1.val (restrictIndices requested within) i.2) := by
  rw [selectedBlock_of_subset _ _ _ within, pderiv_blockPolynomial_own]

private theorem meanSpecialize_selected (coeff : ∀ v, New v → Option (Old v) → ℝ)
    (active : Finset V) (requested : (v : ↥active) → New v.val)
    (B : Finset V) (within : B ⊆ active) :
    meanSpecialize (selectedBlock (admissible := admissible) coeff active requested B) =
      (if B.card = 1 then selectedBlock coeff active requested B else 0) := by
  rw [selectedBlock_of_subset _ _ _ within]
  by_cases singleton : B.card = 1
  · rw [ite_eq_left singleton, meanSpecialize_blockPolynomial_single _ _ _ singleton]
  · rw [ite_eq_right singleton, meanSpecialize_blockPolynomial_nonsingle _ _ _ singleton]

omit [DecidableEq V] [∀ v, Fintype (Old v)] in
private theorem pderiv_prod_zero {J : Type*} (i : Label admissible Old) (indices : Finset J)
    (factor : J → Polynomial admissible Old)
    (noDerivative : ∀ j ∈ indices, pderiv i (factor j) = 0) :
    pderiv i (∏ j ∈ indices, factor j) = 0 := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, pderiv_one]
  | insert j js absent ih =>
    rw [Finset.prod_insert absent, pderiv_mul, noDerivative j (Finset.mem_insert_self _ _),
      ih (fun k hk => noDerivative k (Finset.mem_insert_of_mem hk)), zero_mul, mul_zero, add_zero]

private theorem pderiv_selected_product (coeff : ∀ v, New v → Option (Old v) → ℝ)
    (active : Finset V) (requested : (v : ↥active) → New v.val)
    (i : Label admissible Old) (blocks : Finset (Finset V)) :
    pderiv i (∏ B ∈ blocks, selectedBlock coeff active requested B) =
      (if i.1.val ∈ blocks then
        pderiv i (selectedBlock coeff active requested i.1.val) *
          ∏ B ∈ blocks.erase i.1.val, selectedBlock coeff active requested B
      else 0) := by
  classical
  by_cases present : i.1.val ∈ blocks
  · rw [ite_eq_left present, ← Finset.mul_prod_erase blocks (selectedBlock coeff active requested) present,
      pderiv_mul]
    rw [pderiv_prod_zero i _ _ (fun B hb =>
      pderiv_selected_off coeff active requested i B (Finset.ne_of_mem_erase hb)), mul_zero, add_zero]
  · rw [ite_eq_right present]
    exact pderiv_prod_zero _ _ _ (fun B hb =>
      pderiv_selected_off coeff active requested i B (fun same => present (same ▸ hb)))

omit [∀ v, Fintype (Old v)] in
private theorem blockCoefficient_split (coeff : ∀ v, New v → Option (Old v) → ℝ)
    (admitSingleton : ∀ v : V, admissible {v})
    (active : Finset V) (requested : (v : ↥active) → New v.val)
    (pair : Label admissible Old) (within : pair.1.val ⊆ active)
    (v w : ↥pair.1.val) (different : v.val ≠ w.val) (two : pair.1.val = {v.val, w.val}) :
    blockCoefficient coeff pair.1.val (restrictIndices requested within) pair.2 =
      blockCoefficient coeff {v.val}
        (restrictIndices requested (Finset.singleton_subset_iff.mpr (within v.property)))
        (singletonKey admitSingleton pair v).2 *
      blockCoefficient coeff {w.val}
        (restrictIndices requested (Finset.singleton_subset_iff.mpr (within w.property)))
        (singletonKey admitSingleton pair w).2 := by
  classical
  let value (x : V) := if inPair : x ∈ pair.1.val then
    coeff x (requested ⟨x, within inPair⟩) (some (pair.2 ⟨x, inPair⟩)) else 1
  have big : blockCoefficient coeff pair.1.val (restrictIndices requested within) pair.2 =
      ∏ x ∈ pair.1.val, value x := by
    unfold blockCoefficient
    rw [← Finset.prod_attach pair.1.val value]
    apply Finset.prod_congr rfl
    intro x _
    rw [show value x.val = _ by unfold value; rw [dite_eq_left x.property]]
    rfl
  have small (x : ↥pair.1.val) :
      blockCoefficient coeff {x.val}
        (restrictIndices requested (Finset.singleton_subset_iff.mpr (within x.property)))
        (singletonKey admitSingleton pair x).2 = value x.val := by
    have each (y : ↥({x.val} : Finset V)) : y.val ∈ pair.1.val :=
      Finset.singleton_subset_iff.mpr x.property y.property
    have product :
        blockCoefficient coeff {x.val}
          (restrictIndices requested (Finset.singleton_subset_iff.mpr (within x.property)))
          (singletonKey admitSingleton pair x).2 = ∏ y ∈ ({x.val} : Finset V), value y := by
      unfold blockCoefficient
      rw [← Finset.prod_attach ({x.val} : Finset V) value]
      apply Finset.prod_congr rfl
      intro y _
      rw [show value y.val = _ by unfold value; rw [dite_eq_left (each y)]]
      rfl
    rw [product, Finset.prod_singleton]
  rw [big, small, small]
  calc
    _ = ∏ x ∈ ({v.val, w.val} : Finset V), value x :=
      congrArg (fun b : Finset V => ∏ x ∈ b, value x) two
    _ = _ := by simp [different]

variable [Fintype V]

private theorem meanSpecialize_moment_of_singletons
    (coeff : ∀ v, New v → Option (Old v) → ℝ)
    (active : Finset V) (requested : (v : ↥active) → New v.val) :
    meanSpecialize (affineMomentPolynomial (admissible := admissible) coeff active requested) =
      ∏ B ∈ (discrete active).val, selectedBlock coeff active requested B := by
  classical
  rw [affineMomentPolynomial_as_blockSum, map_sum, Finset.sum_eq_single (discrete active)]
  · rw [map_prod]
    apply Finset.prod_congr rfl
    intro B present
    rw [meanSpecialize_selected _ _ _ _ (part_subset (discrete active) ⟨B, present⟩),
      ite_eq_left (discrete_card_one active present)]
  · intro p _ notDiscrete
    obtain ⟨B, present, nonsingle⟩ : ∃ B ∈ p.val, B.card ≠ 1 := by
      by_contra every
      apply notDiscrete
      apply eq_discrete_of_singletons
      intro B present
      by_contra n
      exact every ⟨B, present, n⟩
    rw [map_prod]
    apply Finset.prod_eq_zero present
    rw [meanSpecialize_selected _ _ _ _ (part_subset p ⟨B, present⟩), ite_eq_right nonsingle]
  · intro missing
    exact (missing (Finset.mem_univ _)).elim

private theorem meanSpecialize_pairDeriv_of_one_pair
    (coeff : ∀ v, New v → Option (Old v) → ℝ)
    (active : Finset V) (requested : (v : ↥active) → New v.val)
    (pair : Label admissible Old) (within : pair.1.val ⊆ active) (nonempty : pair.1.val.Nonempty) :
    meanSpecialize (pderiv pair (affineMomentPolynomial coeff active requested)) =
      C (blockCoefficient coeff pair.1.val (restrictIndices requested within) pair.2) *
        ∏ B ∈ outsideSingletons active pair.1.val, selectedBlock coeff active requested B := by
  classical
  let target : Partition active := withBlock within nonempty
  rw [affineMomentPolynomial_as_blockSum]
  simp only [map_sum]
  rw [Finset.sum_eq_single target]
  · rw [pderiv_selected_product, ite_eq_left (withBlock_mem within nonempty),
      pderiv_selected_own coeff active requested pair within,
      map_mul, meanSpecialize_C, map_prod]
    change _ = C (blockCoefficient coeff pair.1.val (restrictIndices requested within) pair.2) *
      ∏ B ∈ outsideSingletons active pair.1.val, selectedBlock coeff active requested B
    rw [show target.val.erase pair.1.val = _ from withBlock_erase within nonempty]
    congr 1
    apply Finset.prod_congr rfl
    intro B present
    have inTarget : B ∈ target.val := by
      rw [show target.val = _ from withBlock_parts within nonempty]
      exact Finset.mem_union.mpr (Or.inr present)
    rw [meanSpecialize_selected _ _ _ _ (part_subset target ⟨B, inTarget⟩),
      ite_eq_left (outsideSingletons_card_one present)]
  · intro p _ other
    rw [pderiv_selected_product]
    by_cases included : pair.1.val ∈ p.val
    · rw [ite_eq_left included, map_mul, map_prod]
      obtain ⟨B, present, nonsingle⟩ : ∃ B ∈ p.val.erase pair.1.val, B.card ≠ 1 := by
        by_contra all
        apply other
        apply eq_withBlock_of_other_singletons p within nonempty included
        intro B present
        by_contra n
        exact all ⟨B, present, n⟩
      have eliminated : (∏ B ∈ p.val.erase pair.1.val,
          meanSpecialize (selectedBlock (admissible := admissible) coeff active requested B)) = 0 := by
        apply Finset.prod_eq_zero present
        rw [meanSpecialize_selected _ _ _ _
          (part_subset p ⟨B, Finset.mem_of_mem_erase present⟩), ite_eq_right nonsingle]
      rw [eliminated, mul_zero]
    · rw [ite_eq_right included, map_zero]
  · intro missing
    exact (missing (Finset.mem_univ _)).elim

/-- The derivative at a two-site cumulant, followed by singleton
specialization, equals the mixed derivative at the corresponding means. -/
theorem paired_derivative_eq_singletons (coeff : ∀ v, New v → Option (Old v) → ℝ)
    (admitSingleton : ∀ v : V, admissible {v})
    (active : Finset V) (requested : (v : ↥active) → New v.val)
    (pair : Label admissible Old) (within : pair.1.val ⊆ active)
    (v w : ↥pair.1.val) (different : v.val ≠ w.val) (two : pair.1.val = {v.val, w.val}) :
    meanSpecialize (pderiv pair (affineMomentPolynomial coeff active requested)) =
      pderiv (singletonKey admitSingleton pair w) (pderiv (singletonKey admitSingleton pair v)
        (meanSpecialize (affineMomentPolynomial coeff active requested))) := by
  classical
  let left := singletonKey admitSingleton pair v
  let right := singletonKey admitSingleton pair w
  have vWithin : left.1.val ⊆ active := Finset.singleton_subset_iff.mpr (within v.property)
  have wWithin : right.1.val ⊆ active := Finset.singleton_subset_iff.mpr (within w.property)
  have hasLeft : left.1.val ∈ (discrete active).val := discrete_mem active (within v.property)
  have hasRight : right.1.val ∈ (discrete active).val.erase left.1.val := by
    refine Finset.mem_erase.mpr ⟨?_, discrete_mem active (within w.property)⟩
    exact fun h => different ((Finset.singleton_injective h).symm)
  change _ = pderiv right (pderiv left _)
  rw [meanSpecialize_pairDeriv_of_one_pair coeff active requested pair within ⟨v.val, v.property⟩,
    meanSpecialize_moment_of_singletons, pderiv_selected_product, ite_eq_left hasLeft,
    pderiv_selected_own _ _ _ _ vWithin, pderiv_C_mul, pderiv_selected_product, ite_eq_left hasRight,
    pderiv_selected_own _ _ _ _ wWithin, ← mul_assoc, ← map_mul]
  rw [blockCoefficient_split coeff admitSingleton active requested pair within v w different two]
  congr 1
  change (∏ B ∈ outsideSingletons active pair.1.val, selectedBlock coeff active requested B) =
    ∏ B ∈ (((discrete active).val.erase {v.val}).erase {w.val}), selectedBlock coeff active requested B
  rw [discrete_erase_pair]
  exact congrArg (fun b : Finset V =>
    ∏ D ∈ outsideSingletons active b, selectedBlock coeff active requested D) two

section ResponseEvents

open WorldTerms FiniteExogenous ControlledCumulantMap ControlledTau

variable {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]

/-- The paired-cumulant derivative identity for the actual response-event
polynomial, obtained term by term on its response tuples. -/
theorem paired_event_derivative_eq_singletons (reference : Valuation Value)
    (bidirected : V → V → Prop) (event : ResponseState Value graph → Prop)
    (pair : Label (Connected bidirected) (Basis (graph := graph) reference))
    (v w : ↥pair.1.val) (different : v.val ≠ w.val) (two : pair.1.val = {v.val, w.val}) :
    meanSpecialize (pderiv pair (eventPolynomial reference bidirected event)) =
      pderiv (singletonKey (singleton_connected bidirected) pair w)
        (pderiv (singletonKey (singleton_connected bidirected) pair v)
          (meanSpecialize (eventPolynomial reference bidirected event))) := by
  classical
  unfold eventPolynomial
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro tables _
  by_cases accepted : event tables
  · rw [ite_eq_left accepted]
    exact paired_derivative_eq_singletons _ (singleton_connected bidirected) _ _
      pair (Finset.subset_univ _) v w different two
  · simp only [ite_eq_right accepted, map_zero]

end ResponseEvents

#print axioms paired_derivative_eq_singletons
#print axioms paired_event_derivative_eq_singletons

end CtfLean.PairInteractionDerivative
