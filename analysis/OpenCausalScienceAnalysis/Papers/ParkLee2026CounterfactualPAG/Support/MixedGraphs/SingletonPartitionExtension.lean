import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CombinatorialCumulants

/-! Adjoin the vertices outside a subset as prescribed singleton blocks. -/

namespace CtfLean.SingletonPartitionExtension

open CombinatorialCumulants

variable {V : Type} [DecidableEq V] {active kept : Finset V}

def outsideSingletons (active kept : Finset V) : Finset (Finset V) :=
  (active \ kept).image fun v => {v}

def Forced (kept : Finset V) (p : Partition active) : Prop :=
  outsideSingletons active kept ⊆ p.val

private theorem old_disjoint (p : Partition kept) :
    Disjoint p.val (outsideSingletons active kept) := by
  apply Finset.disjoint_left.mpr
  intro b old new
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp new
  exact (Finset.mem_sdiff.mp hv).2 (part_subset p ⟨{v}, old⟩ (Finset.mem_singleton_self v))

theorem disjoint_added_singletons (p : Partition kept) :
    Disjoint p.val (outsideSingletons active kept) :=
  old_disjoint p

def extend (kept_in_active : kept ⊆ active) (p : Partition kept) : Partition active := by
  refine ⟨p.val ∪ outsideSingletons active kept, ⟨?_, ?_, ?_⟩⟩
  · intro b present
    rcases Finset.mem_union.mp present with old | new
    · exact p.property.1 b old
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp new
      exact ⟨v, Finset.mem_singleton_self v⟩
  · intro A presentA B presentB diff
    rcases Finset.mem_union.mp presentA with oldA | newA
    · rcases Finset.mem_union.mp presentB with oldB | newB
      · exact p.property.2.1 A oldA B oldB diff
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp newB
        exact Finset.disjoint_left.mpr (fun x inA inB =>
          (Finset.mem_sdiff.mp hv).2 ((Finset.mem_singleton.mp inB) ▸ part_subset p ⟨A, oldA⟩ inA))
    · rcases Finset.mem_union.mp presentB with oldB | newB
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp newA
        exact Finset.disjoint_left.mpr (fun x inA inB =>
          (Finset.mem_sdiff.mp hv).2 ((Finset.mem_singleton.mp inA) ▸ part_subset p ⟨B, oldB⟩ inB))
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp newA
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp newB
        exact Finset.disjoint_left.mpr (fun x inU inV => diff
          (congrArg (fun v : V => ({v} : Finset V))
            ((Finset.mem_singleton.mp inU).symm.trans (Finset.mem_singleton.mp inV))))
  · intro v
    constructor
    · intro hv
      by_cases inKept : v ∈ kept
      · obtain ⟨b, present, member⟩ := (p.property.2.2 v).mp inKept
        exact ⟨b, Finset.mem_union.mpr (Or.inl present), member⟩
      · refine ⟨{v}, Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ?_)),
          Finset.mem_singleton_self v⟩
        exact ⟨v, Finset.mem_sdiff.mpr ⟨hv, inKept⟩, rfl⟩
    · rintro ⟨b, present, member⟩
      rcases Finset.mem_union.mp present with old | new
      · exact kept_in_active (part_subset p ⟨b, old⟩ member)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp new
        exact (Finset.mem_singleton.mp member).symm ▸ (Finset.mem_sdiff.mp hu).1

theorem extend_parts (kept_in_active : kept ⊆ active) (p : Partition kept) :
    (extend kept_in_active p).val = p.val ∪ outsideSingletons active kept := rfl

private theorem block_is_kept_or_singleton (p : Partition active) (forced : Forced kept p)
    (b : ↥p.val) : b.val ⊆ kept ∨ b.val ∈ outsideSingletons active kept := by
  classical
  by_cases all : b.val ⊆ kept
  · exact Or.inl all
  · have outside : ∃ v ∈ b.val, v ∉ kept := by
      by_contra none
      apply all
      intro v hv
      by_contra h
      exact none ⟨v, hv, h⟩
    obtain ⟨v, inB, notKept⟩ := outside
    have vSingleton : ({v} : Finset V) ∈ outsideSingletons active kept :=
      Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨part_subset p b inB, notKept⟩, rfl⟩
    have same : b.val = {v} := by
      by_contra different
      exact Finset.disjoint_left.mp
        (p.property.2.1 b.val b.property {v} (forced vSingleton) different) inB
        (Finset.mem_singleton_self _)
    rw [same]
    exact Or.inr vSingleton

noncomputable def remove (kept_in_active : kept ⊆ active) (p : Partition active) (forced : Forced kept p) : Partition kept := by
  classical
  refine ⟨p.val.filter (fun b => b ⊆ kept), ⟨?_, ?_, ?_⟩⟩
  · intro b present
    exact p.property.1 b (Finset.mem_filter.mp present).1
  · intro b presentB c presentC different
    exact p.property.2.1 b (Finset.mem_filter.mp presentB).1 c (Finset.mem_filter.mp presentC).1 different
  · intro v
    constructor
    · intro inKept
      obtain ⟨b, inParts, inB⟩ := (p.property.2.2 v).mp (kept_in_active inKept)
      rcases block_is_kept_or_singleton p forced ⟨b, inParts⟩ with small | excluded
      · exact ⟨b, Finset.mem_filter.mpr ⟨inParts, small⟩, inB⟩
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp excluded
        exact False.elim ((Finset.mem_sdiff.mp hw).2 ((Finset.mem_singleton.mp inB) ▸ inKept))
    · rintro ⟨b, h, inB⟩
      exact (Finset.mem_filter.mp h).2 inB

noncomputable def extensionEquiv (kept_in_active : kept ⊆ active) :
    Partition kept ≃ {p : Partition active // Forced kept p} where
  toFun p := ⟨extend kept_in_active p, fun _ present => Finset.mem_union.mpr (Or.inr present)⟩
  invFun p := remove kept_in_active p.val p.property
  left_inv p := by
    classical
    apply Subtype.ext
    change (p.val ∪ outsideSingletons active kept).filter _ = p.val
    ext b
    rw [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨old | new, inKept⟩
      · exact old
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp new
        exact False.elim ((Finset.mem_sdiff.mp hv).2 (inKept (Finset.mem_singleton_self v)))
    · intro present
      exact ⟨Or.inl present, part_subset p ⟨b, present⟩⟩
  right_inv p := by
    classical
    apply Subtype.ext
    apply Subtype.ext
    change (p.val.val.filter _ ∪ outsideSingletons active kept) = p.val.val
    ext b
    rw [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨present, _⟩ | outside)
      · exact present
      · exact p.property outside
    · intro present
      rcases block_is_kept_or_singleton p.val p.property ⟨b, present⟩ with small | outside
      · exact Or.inl ⟨present, small⟩
      · exact Or.inr outside

#print axioms extensionEquiv

end CtfLean.SingletonPartitionExtension
