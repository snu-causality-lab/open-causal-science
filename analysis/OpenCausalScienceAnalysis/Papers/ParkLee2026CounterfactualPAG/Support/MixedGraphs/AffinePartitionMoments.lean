import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SingletonPartitionExtension

/-! Adding the constant one as a local basis choice introduces only
singleton blocks for those sites. -/

namespace CtfLean.AffinePartitionMoments

open CombinatorialCumulants SingletonPartitionExtension
open scoped BigOperators

variable {V K : Type} [DecidableEq V] [CommRing K]
variable {Old : V → Type} {active kept : Finset V}

noncomputable def withConstant (family : Family Old K) : Family (fun v => Option (Old v)) K :=
  fun active requested => by
    classical
    exact if all : ∀ v, (requested v).isSome then
      family active (fun v => (requested v).get (all v))
    else if active.card = 1 then 1 else 0

def chosenIndices (inside : kept ⊆ active)
    (requested : (v : ↥active) → Option (Old v.val))
    (isSelected : ∀ v : ↥active, (requested v).isSome ↔ v.val ∈ kept) :
    (v : ↥kept) → Old v.val :=
  fun v => (requested ⟨v.val, inside v.property⟩).get
    ((isSelected ⟨v.val, inside v.property⟩).mpr v.property)

private theorem omitted_part_zero (family : Family Old K)
    (requested : (v : ↥active) → Option (Old v.val))
    (isSelected : ∀ v : ↥active, (requested v).isSome ↔ v.val ∈ kept)
    (p : Partition active) (notForced : ¬ Forced kept p) :
    partProduct (withConstant family) requested p = 0 := by
  classical
  obtain ⟨b, bOutside, missing⟩ : ∃ b ∈ outsideSingletons active kept, b ∉ p.val := by
    by_contra none
    apply notForced
    intro b outside
    by_contra h
    exact none ⟨b, outside, h⟩
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp bOutside
  have present := (Finset.mem_sdiff.mp hv).1
  have notKept := (Finset.mem_sdiff.mp hv).2
  obtain ⟨piece, presentPiece, member⟩ := (p.property.2.2 v).mp present
  let B : ↥p.val := ⟨piece, presentPiece⟩
  have noAll : ¬ ∀ w,
      (restrictIndices (Basis := fun v => Option (Old v)) requested (part_subset p B) w).isSome := by
    intro hw
    exact notKept ((isSelected ⟨v, present⟩).mp (hw ⟨v, member⟩))
  have notSingleton : B.val.card ≠ 1 := by
    intro card
    obtain ⟨u, singleton⟩ := Finset.card_eq_one.mp card
    have vu : v = u := Finset.mem_singleton.mp (singleton ▸ member)
    subst u
    exact missing (singleton ▸ presentPiece)
  unfold partProduct
  apply Finset.prod_eq_zero (i := B) (Finset.mem_attach _ _)
  simp only [withConstant, dite_eq_right noAll, ite_eq_right notSingleton]

private theorem extended_product (family : Family Old K) (inside : kept ⊆ active)
    (requested : (v : ↥active) → Option (Old v.val))
    (isSelected : ∀ v : ↥active, (requested v).isSome ↔ v.val ∈ kept)
    (q : Partition kept) :
    partProduct (withConstant family) requested (extend inside q) =
      partProduct family (chosenIndices inside requested isSelected) q := by
  classical
  let value (B : Finset V) :=
    if contained : B ⊆ active then withConstant family B (restrictIndices (Basis := fun v => Option (Old v)) requested contained) else 0
  have expanded : partProduct (withConstant family) requested (extend inside q) =
      ∏ B ∈ (extend inside q).val, value B := by
    unfold partProduct
    rw [← Finset.prod_attach (extend inside q).val value]
    apply Finset.prod_congr rfl
    intro B _
    simp only [value, dite_eq_left (part_subset (extend inside q) B)]
  rw [expanded, extend_parts, Finset.prod_union (disjoint_added_singletons q)]
  have extra : (∏ B ∈ outsideSingletons active kept, value B) = 1 := by
    apply Finset.prod_eq_one
    intro B hB
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hB
    have present := (Finset.mem_sdiff.mp hv).1
    have notKept := (Finset.mem_sdiff.mp hv).2
    have contained : ({v} : Finset V) ⊆ active := Finset.singleton_subset_iff.mpr present
    have noAll : ¬ ∀ a, (restrictIndices (Basis := fun v => Option (Old v)) requested contained a).isSome := by
      intro all
      exact notKept ((isSelected ⟨v, present⟩).mp (all ⟨v, Finset.mem_singleton_self v⟩))
    simp only [value, dite_eq_left contained, withConstant, dite_eq_right noAll, Finset.card_singleton, ite_true]
  rw [extra, mul_one, ← Finset.prod_attach q.val value]
  unfold partProduct
  apply Finset.prod_congr rfl
  intro B _
  have contained := (part_subset q B).trans inside
  have selected (v : ↥B.val) : (restrictIndices (Basis := fun v => Option (Old v)) requested contained v).isSome :=
    (isSelected ⟨v.val, contained v.property⟩).mpr (part_subset q B v.property)
  simp only [value, dite_eq_left contained, withConstant, dite_eq_left selected]
  rfl

variable [Fintype V]

theorem partitionMoment_withConstant (family : Family Old K) (inside : kept ⊆ active)
    (requested : (v : ↥active) → Option (Old v.val))
    (isSelected : ∀ v : ↥active, (requested v).isSome ↔ v.val ∈ kept) :
    partitionMoment (withConstant family) active requested =
      partitionMoment family kept (chosenIndices inside requested isSelected) := by
  classical
  unfold partitionMoment
  rw [← Fintype.sum_subtype_add_sum_subtype (Forced kept)
    (partProduct (withConstant family) requested)]
  have discarded :
      (∑ p : {p : Partition active // ¬ Forced kept p},
        partProduct (withConstant family) requested p.val) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    exact omitted_part_zero family requested isSelected p.val p.property
  rw [discarded, add_zero]
  symm
  apply Finset.sum_equiv (extensionEquiv inside)
  · intro p
    exact iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)
  · intro p _
    exact (extended_product family inside requested isSelected p).symm

#print axioms partitionMoment_withConstant

end CtfLean.AffinePartitionMoments
