import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SingletonPartitionExtension

/-! The two partitions used in singleton specialization: the discrete
partition and a partition with one distinguished block. -/

namespace CtfLean.DistinguishedPartition

open CombinatorialCumulants SingletonPartitionExtension

variable {V : Type} [DecidableEq V] {active target : Finset V}

def withBlock (within : target ⊆ active) (nonempty : target.Nonempty) : Partition active :=
  extend within (singlePart target nonempty)

theorem withBlock_parts (within : target ⊆ active) (nonempty : target.Nonempty) :
    (withBlock within nonempty).val = {target} ∪ outsideSingletons active target := rfl

theorem outsideSingletons_card_one {B : Finset V} (present : B ∈ outsideSingletons active target) :
    B.card = 1 := by
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp present
  exact Finset.card_singleton _

theorem target_not_outside : target ∉ outsideSingletons active target := by
  intro present
  obtain ⟨v, outside, same⟩ := Finset.mem_image.mp present
  exact (Finset.mem_sdiff.mp outside).2 (same ▸ Finset.mem_singleton_self v)

theorem withBlock_erase (within : target ⊆ active) (nonempty : target.Nonempty) :
    (withBlock within nonempty).val.erase target = outsideSingletons active target := by
  ext B
  rw [Finset.mem_erase, withBlock_parts, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨different, same | other⟩
    · exact False.elim (different same)
    · exact other
  · intro other
    exact ⟨fun same => target_not_outside (same ▸ other), Or.inr other⟩

theorem withBlock_mem (within : target ⊆ active) (nonempty : target.Nonempty) :
    target ∈ (withBlock within nonempty).val := by
  rw [withBlock_parts]
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_singleton_self _))

theorem erase_eq_outside_of_other_singletons (p : Partition active)
    (present : target ∈ p.val) (all : ∀ B ∈ p.val.erase target, B.card = 1) :
    p.val.erase target = outsideSingletons active target := by
  ext B
  constructor
  · intro inRemaining
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (all B inRemaining)
    have disjoint := p.property.2.1 {v} (Finset.mem_of_mem_erase inRemaining) target present
      (Finset.ne_of_mem_erase inRemaining)
    have notInTarget : v ∉ target := Finset.disjoint_left.mp disjoint (Finset.mem_singleton_self _)
    have inActive := part_subset p ⟨{v}, Finset.mem_of_mem_erase inRemaining⟩
      (Finset.mem_singleton_self v)
    exact Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨inActive, notInTarget⟩, rfl⟩
  · intro fromOutside
    obtain ⟨v, outside, rfl⟩ := Finset.mem_image.mp fromOutside
    have ⟨inActive, notInTarget⟩ := Finset.mem_sdiff.mp outside
    obtain ⟨D, inD, member⟩ := (p.property.2.2 v).mp inActive
    have other : D ≠ target := fun same => notInTarget (same ▸ member)
    have inRemaining := Finset.mem_erase.mpr ⟨other, inD⟩
    obtain ⟨u, single⟩ := Finset.card_eq_one.mp (all D inRemaining)
    have equal : v = u := Finset.mem_singleton.mp (single ▸ member)
    subst u
    exact single ▸ inRemaining

theorem eq_withBlock_of_other_singletons (p : Partition active)
    (within : target ⊆ active) (nonempty : target.Nonempty)
    (present : target ∈ p.val) (all : ∀ B ∈ p.val.erase target, B.card = 1) :
    p = withBlock within nonempty := by
  apply Subtype.ext
  rw [← Finset.insert_erase present, erase_eq_outside_of_other_singletons p present all, withBlock_parts,
    Finset.singleton_union]

private def emptyPartition : Partition (∅ : Finset V) :=
  ⟨∅, by simp [BlockPartitionWeights.LabeledPartition]⟩

def discrete (active : Finset V) : Partition active :=
  extend (Finset.empty_subset active) emptyPartition

theorem discrete_parts (active : Finset V) :
    (discrete active).val = active.image (fun v => {v}) := by
  unfold discrete
  rw [extend_parts]
  simp [emptyPartition, outsideSingletons]

theorem discrete_mem (active : Finset V) {v : V} (vIn : v ∈ active) :
    ({v} : Finset V) ∈ (discrete active).val := by
  rw [discrete_parts]
  exact Finset.mem_image.mpr ⟨v, vIn, rfl⟩

theorem discrete_card_one (active : Finset V) {B : Finset V}
    (present : B ∈ (discrete active).val) : B.card = 1 := by
  rw [discrete_parts] at present
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp present
  exact Finset.card_singleton _

theorem eq_discrete_of_singletons (p : Partition active) (all : ∀ B ∈ p.val, B.card = 1) :
    p = discrete active := by
  apply Subtype.ext
  rw [discrete_parts]
  ext B
  constructor
  · intro present
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (all B present)
    exact Finset.mem_image.mpr ⟨v, part_subset p ⟨{v}, present⟩ (Finset.mem_singleton_self v), rfl⟩
  · intro present
    obtain ⟨v, inActive, rfl⟩ := Finset.mem_image.mp present
    obtain ⟨D, inD, member⟩ := (p.property.2.2 v).mp inActive
    obtain ⟨w, single⟩ := Finset.card_eq_one.mp (all D inD)
    have equal : v = w := Finset.mem_singleton.mp (single ▸ member)
    subst w
    exact single ▸ inD

theorem discrete_erase_pair (active : Finset V) (v w : V) :
    (((discrete active).val.erase {v}).erase {w}) = outsideSingletons active {v, w} := by
  ext B
  rw [Finset.mem_erase, Finset.mem_erase, discrete_parts]
  constructor
  · rintro ⟨differentW, differentV, inDiscrete⟩
    obtain ⟨u, inActive, rfl⟩ := Finset.mem_image.mp inDiscrete
    have notV : u ≠ v := fun h => differentV (congrArg (fun a : V => ({a} : Finset V)) h)
    have notW : u ≠ w := fun h => differentW (congrArg (fun a : V => ({a} : Finset V)) h)
    exact Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨inActive, by simp [notV, notW]⟩, rfl⟩
  · intro present
    obtain ⟨u, uOutside, rfl⟩ := Finset.mem_image.mp present
    obtain ⟨inActive, apart⟩ := Finset.mem_sdiff.mp uOutside
    have notV : u ≠ v := fun same => apart (by simp [same])
    have notW : u ≠ w := fun same => apart (by simp [same])
    exact ⟨by simp [notW], by simp [notV], Finset.mem_image.mpr ⟨u, inActive, rfl⟩⟩

#print axioms eq_withBlock_of_other_singletons
#print axioms eq_discrete_of_singletons
#print axioms discrete_erase_pair

end CtfLean.DistinguishedPartition
