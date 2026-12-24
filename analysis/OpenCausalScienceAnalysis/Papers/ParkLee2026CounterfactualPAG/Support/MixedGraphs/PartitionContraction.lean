import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CombinatorialCumulants
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Contracting a partition family along a separate linear map at each
vertex commutes with the partition moment sum. -/

namespace CtfLean.PartitionContraction

open CombinatorialCumulants
open scoped BigOperators

variable {V K : Type} {Old New : V → Type} [DecidableEq V] [CommRing K]
variable [∀ v, Fintype (Old v)]

noncomputable def contract (family : Family Old K) (coeff : ∀ v, New v → Old v → K) :
    Family New K :=
  fun active requested => ∑ selected : (v : ↥active) → Old v.val,
    family active selected * ∏ v : ↥active, coeff v.val (requested v) (selected v)

private abbrev joinSites {active : Finset V} (part : Partition active)
    (site : Σ block : ↥part.val, ↥block.val) : ↥active :=
  ⟨site.2.val, part_subset part site.1 site.2.property⟩

omit [DecidableEq V] [∀ v, Fintype (Old v)] [CommRing K] in
private theorem joinSites_bijective {active : Finset V} (part : Partition active) :
    Function.Bijective (joinSites part) := by
  constructor
  · rintro ⟨a, x⟩ ⟨b, y⟩ same
    have values : x.val = y.val := congrArg Subtype.val same
    have sameBlock : a = b := by
      by_contra different
      have disjoint := part.property.2.1 a.val a.property b.val b.property
        (fun same => different (Subtype.ext same))
      exact Finset.disjoint_left.mp disjoint x.property (values.symm ▸ y.property)
    subst b
    have sameSite : x = y := Subtype.ext values
    subst y
    rfl
  · intro v
    obtain ⟨B, inParts, inBlock⟩ := (part.property.2.2 v.val).mp v.property
    exact ⟨⟨⟨B, inParts⟩, ⟨v.val, inBlock⟩⟩, rfl⟩

private noncomputable abbrev siteEquiv {active : Finset V} (part : Partition active) :
    (Σ block : ↥part.val, ↥block.val) ≃ ↥active :=
  Equiv.ofBijective (joinSites part) (joinSites_bijective part)

private noncomputable def splitIndices {active : Finset V} (part : Partition active) :
    ((v : ↥active) → Old v.val) ≃ ((block : ↥part.val) → (v : ↥block.val) → Old v.val) := by
  let transport : ((v : ↥active) → Old v.val) ≃
      ((s : Σ block : ↥part.val, ↥block.val) → Old s.2.val) :=
    Equiv.piCongrLeft' (fun v : ↥active => Old v.val) (siteEquiv part).symm
  exact transport.trans (Equiv.piCurry (fun (block : ↥part.val) (v : ↥block.val) => Old v.val))

omit [DecidableEq V] [∀ v, Fintype (Old v)] in
private theorem splitIndices_apply {active : Finset V} (part : Partition active)
    (selected : (v : ↥active) → Old v.val) (block : ↥part.val) (v : ↥block.val) :
    splitIndices part selected block v = restrictIndices selected (part_subset part block) v := rfl

omit [DecidableEq V] in
private theorem prod_across_blocks {active : Finset V} (part : Partition active) (f : ↥active → K) :
    (∏ block : ↥part.val, ∏ v : ↥block.val, f (joinSites part ⟨block, v⟩)) = ∏ v, f v := by
  classical
  rw [Finset.prod_sigma']
  apply Finset.prod_equiv (siteEquiv part)
  · intro i
    exact iff_of_true (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      (Finset.mem_univ _)
  · intro i _
    rfl

private theorem contract_partition_product (family : Family Old K)
    (coeff : ∀ v, New v → Old v → K) {active : Finset V}
    (requested : (v : ↥active) → New v.val) (part : Partition active) :
    partProduct (contract family coeff) requested part =
      ∑ selected : (v : ↥active) → Old v.val, partProduct family selected part *
        ∏ v : ↥active, coeff v.val (requested v) (selected v) := by
  classical
  let term (block : ↥part.val) (indices : (v : ↥block.val) → Old v.val) : K :=
    family block.val indices *
      ∏ v : ↥block.val, coeff v.val (requested (joinSites part ⟨block, v⟩)) (indices v)
  change (∏ block : ↥part.val, ∑ indices, term block indices) = _
  rw [Fintype.prod_sum]
  apply Finset.sum_equiv (splitIndices (Old := Old) part).symm
  · intro q
    exact iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)
  · intro across _
    let selected := (splitIndices (Old := Old) part).symm across
    have restricts (block : ↥part.val) :
        restrictIndices selected (part_subset part block) = across block := by
      funext v
      rw [← splitIndices_apply]
      exact congrFun (congrFun ((splitIndices (Old := Old) part).apply_symm_apply across) block) v
    change (∏ block, term block (across block)) =
      partProduct family selected part * ∏ v, coeff v.val (requested v) (selected v)
    unfold term partProduct
    rw [Finset.prod_mul_distrib]
    have equal_left :
        (∏ block : ↥part.val, family block.val (across block)) =
          ∏ block : ↥part.val, family block.val (restrictIndices selected (part_subset part block)) :=
      Finset.prod_congr rfl (fun block _ => congrArg (family block.val) (restricts block).symm)
    rw [equal_left]
    apply congrArg (fun a => (∏ block : ↥part.val,
      family block.val (restrictIndices selected (part_subset part block))) * a)
    calc
      (∏ block : ↥part.val, ∏ v : ↥block.val,
        coeff v.val (requested (joinSites part ⟨block, v⟩)) (across block v)) =
        ∏ block : ↥part.val, ∏ v : ↥block.val,
          coeff v.val (requested (joinSites part ⟨block, v⟩)) (selected (joinSites part ⟨block, v⟩)) := by
        apply Finset.prod_congr rfl
        intro block _
        apply Finset.prod_congr rfl
        intro v _
        rw [← restricts block]
        rfl
      _ = _ := prod_across_blocks part (fun v => coeff v.val (requested v) (selected v))

variable [Fintype V]

theorem partitionMoment_contract (family : Family Old K)
    (coeff : ∀ v, New v → Old v → K) (active : Finset V)
    (requested : (v : ↥active) → New v.val) :
    partitionMoment (contract family coeff) active requested =
      ∑ selected : (v : ↥active) → Old v.val, partitionMoment family active selected *
        ∏ v : ↥active, coeff v.val (requested v) (selected v) := by
  classical
  unfold partitionMoment
  simp only [contract_partition_product, Finset.sum_mul]
  rw [Finset.sum_comm]

#print axioms partitionMoment_contract

end CtfLean.PartitionContraction
