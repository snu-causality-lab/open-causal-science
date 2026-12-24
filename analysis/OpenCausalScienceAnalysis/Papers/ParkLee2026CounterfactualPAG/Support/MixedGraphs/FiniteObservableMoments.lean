import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.KernelRowMoments
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PartitionContraction
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.AffinePartitionMoments

/-! Expand expectations under the finite SCM law along a vertexwise
affine observable change. An absent basis choice contributes the constant one. -/

namespace CtfLean.FiniteObservableMoments

open FiniteExogenous KernelSemantics KernelFactorization FiniteEventSums KernelRowMoments
open CombinatorialCumulants PartitionContraction AffinePartitionMoments
open scoped BigOperators

variable {V State : Type} [Fintype V] [DecidableEq V] [Fintype State]
variable {Old New : V → Type}

noncomputable def atomMoment (law : FiniteLaw State ℝ)
    (observable : ∀ v, Old v → State → ℝ) : Family Old ℝ :=
  fun active requested =>
    ∑ state, mass law (fun other => other = state) *
      ∏ v : ↥active, observable v.val (requested v) state

noncomputable def addConstant (observable : ∀ v, Old v → State → ℝ) :
    ∀ v, Option (Old v) → State → ℝ
  | _, none, _ => 1
  | v, some chosen, state => observable v chosen state

omit [Fintype V] in
theorem atomMoment_linear [∀ v, Fintype (Old v)]
    (law : FiniteLaw State ℝ) (observable : ∀ v, Old v → State → ℝ)
    (coeff : ∀ v, New v → Old v → ℝ) (active : Finset V)
    (requested : (v : ↥active) → New v.val) :
    atomMoment law (fun v j state => ∑ i, coeff v j i * observable v i state) active requested =
      contract (atomMoment law observable) coeff active requested := by
  unfold atomMoment contract
  simp only [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro chosen _
  apply Finset.sum_congr rfl
  intro state _
  ring

private def emptyPartition : Partition (∅ : Finset V) :=
  ⟨∅, by simp [BlockPartitionWeights.LabeledPartition]⟩

omit [DecidableEq V] in
private theorem partitionMoment_empty (family : Family Old ℝ)
    (requested : (v : ↥(∅ : Finset V)) → Old v.val) :
    partitionMoment family ∅ requested = 1 := by
  classical
  have onlyEmpty (p : Partition (∅ : Finset V)) : p = emptyPartition := by
    apply Subtype.ext
    change p.val = ∅
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro block included
    obtain ⟨x, belongs⟩ := p.property.1 block included
    exact Finset.notMem_empty x (part_subset p ⟨block, included⟩ belongs)
  have : Unique (Partition (∅ : Finset V)) := ⟨⟨emptyPartition⟩, onlyEmpty⟩
  unfold partitionMoment
  rw [Fintype.sum_unique, onlyEmpty default]
  simp [partProduct, emptyPartition]

omit [Fintype V] [DecidableEq V] in
private theorem atomMoment_empty (law : FiniteLaw State ℝ)
    (observable : ∀ v, Old v → State → ℝ) (requested : (v : ↥(∅ : Finset V)) → Old v.val) :
    atomMoment law observable ∅ requested = 1 := by
  classical
  have sumMass : (∑ state : State, mass law (fun other => other = state)) = 1 := by
    have total := (finiteProbability law).total
    change mass law (fun _ => True) = 1 at total
    rw [event_mass_as_atom_sum] at total
    simpa only [ite_true, mul_one] using total
  simpa [atomMoment] using sumMass

omit [DecidableEq V] in
theorem atomMoment_eq_partitionMoment (law : FiniteLaw State ℝ)
    (observable : ∀ v, Old v → State → ℝ) (family : Family Old ℝ)
    (moments : HasCumulants (atomMoment law observable) family)
    (active : Finset V) (requested : (v : ↥active) → Old v.val) :
    atomMoment law observable active requested = partitionMoment family active requested := by
  by_cases nonempty : active.Nonempty
  · exact (moments.2 active requested nonempty).symm
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp nonempty
    rw [atomMoment_empty, partitionMoment_empty]

omit [Fintype V] [Fintype State] in
private theorem option_product_of_selected (observable : ∀ v, Old v → State → ℝ)
    {active kept : Finset V} (inside : kept ⊆ active)
    (requested : (v : ↥active) → Option (Old v.val))
    (isSelected : ∀ v : ↥active, (requested v).isSome ↔ v.val ∈ kept)
    (state : State) :
    (∏ v : ↥active, addConstant observable v.val (requested v) state) =
      ∏ v : ↥kept, observable v.val (chosenIndices inside requested isSelected v) state := by
  classical
  let term (v : ↥active) := addConstant observable v.val (requested v) state
  change (∏ v : ↥active, term v) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : ↥active => v.val ∈ kept) term]
  have outsideProduct : (∏ v : {v : ↥active // v.val ∉ kept}, term v.val) = 1 := by
    apply Finset.prod_eq_one
    intro v _
    change addConstant observable v.val.val (requested v.val) state = 1
    cases choice : requested v.val with
    | none => rfl
    | some index => exact (v.property ((isSelected v.val).mp (by rw [choice]; rfl))).elim
  rw [outsideProduct, mul_one]
  let equiv : {v : ↥active // v.val ∈ kept} ≃ ↥kept :=
    { toFun := fun v => ⟨v.val.val, v.property⟩
      invFun := fun v => ⟨⟨v.val, inside v.property⟩, v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply Finset.prod_equiv equiv
  · intro v
    simp
  · intro v _
    have chosen : (requested v.val).isSome := (isSelected v.val).mpr v.property
    have isSome : some ((requested v.val).get chosen) = requested v.val := by simp
    change addConstant observable v.val.val (requested v.val) state =
      observable v.val.val ((requested v.val).get chosen) state
    conv =>
      lhs
      rw [← isSome]
    rfl

theorem atomMoment_addConstant_eq_partitionMoment
    (law : FiniteLaw State ℝ) (observable : ∀ v, Old v → State → ℝ) (family : Family Old ℝ)
    (moments : HasCumulants (atomMoment law observable) family) (active : Finset V)
    (requested : (v : ↥active) → Option (Old v.val)) :
    atomMoment law (addConstant observable) active requested =
      partitionMoment (withConstant family) active requested := by
  classical
  let kept := active.filter (fun v => ∃ member : v ∈ active, (requested ⟨v, member⟩).isSome)
  have inside : kept ⊆ active := Finset.filter_subset _ _
  have selected (v : ↥active) : (requested v).isSome ↔ v.val ∈ kept := by
    constructor
    · intro present
      exact Finset.mem_filter.mpr ⟨v.property, v.property, present⟩
    · intro present
      exact (Finset.mem_filter.mp present).2.choose_spec
  rw [partitionMoment_withConstant family inside requested selected,
    ← atomMoment_eq_partitionMoment law observable family moments kept]
  unfold atomMoment
  apply Finset.sum_congr rfl
  intro state _
  rw [option_product_of_selected observable inside requested selected]

theorem atomMoment_affine [∀ v, Fintype (Old v)]
    (law : FiniteLaw State ℝ) (observable : ∀ v, Old v → State → ℝ) (family : Family Old ℝ)
    (moments : HasCumulants (atomMoment law observable) family)
    (coeff : ∀ v, New v → Option (Old v) → ℝ) (active : Finset V)
    (requested : (v : ↥active) → New v.val) :
    atomMoment law (fun v j state => ∑ opt, coeff v j opt * addConstant observable v opt state)
      active requested =
        partitionMoment (contract (withConstant family) coeff) active requested := by
  rw [atomMoment_linear, partitionMoment_contract]
  unfold contract
  apply Finset.sum_congr rfl
  intro choice _
  rw [atomMoment_addConstant_eq_partitionMoment law observable family moments]

#print axioms atomMoment_linear
#print axioms atomMoment_addConstant_eq_partitionMoment
#print axioms atomMoment_affine

end CtfLean.FiniteObservableMoments
