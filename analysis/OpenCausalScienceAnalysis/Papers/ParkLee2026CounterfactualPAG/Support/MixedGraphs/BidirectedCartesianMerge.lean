import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CartesianPartitions

/-! The quotient of the Cartesian blocks by bidirected connections.
Only vertices already in the active set can connect two blocks. -/

namespace CtfLean.BidirectedCartesianMerge

open CartesianPartitions

variable {V : Type*} [DecidableEq V] {active : Finset V}
variable (base : Finpartition active) (bidirected : V → V → Prop)

def MergeStep (v w : ↥active) : Prop :=
  base.part v.val = base.part w.val ∨ bidirected v.val w.val

abbrev SameMergedBlock (v w : ↥active) :=
  Relation.EqvGen (MergeStep base bidirected) v w

noncomputable def mergedBlock (v : ↥active) : Finset V := by
  classical
  exact active.filter fun w => ∃ member : w ∈ active,
    SameMergedBlock base bidirected v ⟨w, member⟩

theorem mergedBlock_subset (v : ↥active) : mergedBlock base bidirected v ⊆ active := by
  classical
  exact Finset.filter_subset _ _

theorem mem_mergedBlock {v w : ↥active} :
    w.val ∈ mergedBlock base bidirected v ↔ SameMergedBlock base bidirected v w := by
  classical
  constructor
  · intro member
    obtain ⟨_, _, related⟩ := Finset.mem_filter.mp member
    exact related
  · intro related
    exact Finset.mem_filter.mpr ⟨w.property, w.property, related⟩

theorem mergedBlock_eq {v w : ↥active} (related : SameMergedBlock base bidirected v w) :
    mergedBlock base bidirected v = mergedBlock base bidirected w := by
  ext u
  constructor
  · intro member
    let uActive : ↥active := ⟨u, mergedBlock_subset base bidirected v member⟩
    have link := (mem_mergedBlock base bidirected (v := v) (w := uActive)).mp member
    exact (mem_mergedBlock base bidirected (v := w) (w := uActive)).mpr
      (.trans _ _ _ (.symm _ _ related) link)
  · intro member
    let uActive : ↥active := ⟨u, mergedBlock_subset base bidirected w member⟩
    have link := (mem_mergedBlock base bidirected (v := w) (w := uActive)).mp member
    exact (mem_mergedBlock base bidirected (v := v) (w := uActive)).mpr
      (.trans _ _ _ related link)

noncomputable def merge : Finpartition active := by
  classical
  let parts := active.attach.image (mergedBlock base bidirected)
  have self (v : ↥active) : v.val ∈ mergedBlock base bidirected v :=
    (mem_mergedBlock base bidirected).mpr (.refl _)
  refine Finpartition.ofExistsUnique parts ?_ ?_ ?_
  · intro block member
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp member
    exact mergedBlock_subset base bidirected v
  · intro v activeV
    let vActive : ↥active := ⟨v, activeV⟩
    refine ⟨mergedBlock base bidirected vActive,
      ⟨Finset.mem_image.mpr ⟨vActive, Finset.mem_attach _ _, rfl⟩, self vActive⟩, ?_⟩
    rintro block ⟨member, contains⟩
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp member
    exact mergedBlock_eq base bidirected
      ((mem_mergedBlock base bidirected (v := w) (w := vActive)).mp contains)
  · intro member
    obtain ⟨v, _, empty⟩ := Finset.mem_image.mp member
    exact Finset.notMem_empty v.val (empty ▸ self v)

theorem part_eq_mergedBlock (v : ↥active) :
    (merge base bidirected).part v.val = mergedBlock base bidirected v := by
  have listed : mergedBlock base bidirected v ∈ (merge base bidirected).parts :=
    Finset.mem_image.mpr ⟨v, Finset.mem_attach _ _, rfl⟩
  exact ((merge base bidirected).part_eq_iff_mem listed).mpr
    ((mem_mergedBlock base bidirected).mpr (.refl _))

theorem parts_eq_iff_connected {v w : ↥active} :
    (merge base bidirected).part v.val = (merge base bidirected).part w.val ↔
      SameMergedBlock base bidirected v w := by
  rw [part_eq_mergedBlock base bidirected v, part_eq_mergedBlock base bidirected w]
  constructor
  · intro equal
    have self : w.val ∈ mergedBlock base bidirected w :=
      (mem_mergedBlock base bidirected).mpr (.refl _)
    exact (mem_mergedBlock base bidirected (v := v) (w := w)).mp (equal.symm ▸ self)
  · exact mergedBlock_eq base bidirected

def EdgesTogether (p : Finpartition active) : Prop :=
  ∀ v w : ↥active, bidirected v.val w.val → p.part v.val = p.part w.val

theorem merge_edges_together : EdgesTogether bidirected (merge base bidirected) := by
  intro v w edge
  exact (parts_eq_iff_connected base bidirected).mpr (.rel _ _ (Or.inr edge))

theorem base_refines_merge : base ≤ merge base bidirected := by
  intro block listed
  obtain ⟨v, member⟩ := Finset.nonempty_iff_ne_empty.mpr (base.ne_empty listed)
  let vActive : ↥active := ⟨v, base.subset listed member⟩
  let merging := merge base bidirected
  refine ⟨merging.part v, merging.part_mem.mpr vActive.property, ?_⟩
  intro w inBlock
  let wActive : ↥active := ⟨w, base.subset listed inBlock⟩
  have equalBase : base.part v = base.part w :=
    (base.part_eq_of_mem listed member).trans (base.part_eq_of_mem listed inBlock).symm
  have equalMerged := (parts_eq_iff_connected base bidirected (v := vActive) (w := wActive)).mpr
    (.rel _ _ (Or.inl equalBase))
  exact equalMerged.symm ▸ merging.mem_part wActive.property

theorem same_coarser_part {p : Finpartition active} (refines : base ≤ p)
    (edges : EdgesTogether bidirected p) {v w : ↥active}
    (linked : SameMergedBlock base bidirected v w) : p.part v.val = p.part w.val := by
  induction linked with
  | rel first second link =>
    rcases link with same | edge
    · obtain ⟨part, listed, includes⟩ := refines (base.part_mem.mpr first.property)
      have inFirst := includes (base.mem_part first.property)
      have inSecond := includes (same.symm ▸ base.mem_part second.property)
      exact (p.part_eq_of_mem listed inFirst).trans (p.part_eq_of_mem listed inSecond).symm
    · exact edges first second edge
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ left right => exact left.trans right

/-- Every coarsening of the original partition that keeps the bidirected
endpoints together must keep every merged class together. -/
theorem merge_refines {p : Finpartition active} (refines : base ≤ p)
    (edges : EdgesTogether bidirected p) : merge base bidirected ≤ p := by
  intro block listed
  obtain ⟨v, _, rfl⟩ : ∃ v ∈ active.attach, mergedBlock base bidirected v = block :=
    Finset.mem_image.mp listed
  refine ⟨p.part v.val, p.part_mem.mpr v.property, ?_⟩
  intro w member
  let wActive : ↥active := ⟨w, mergedBlock_subset base bidirected v member⟩
  have same := same_coarser_part base bidirected refines edges
    ((mem_mergedBlock base bidirected (v := v) (w := wActive)).mp member)
  exact same.symm ▸ p.mem_part wActive.property

theorem no_edge_between_distinct_blocks {B D : Finset V}
    (inB : B ∈ (merge base bidirected).parts) (inD : D ∈ (merge base bidirected).parts)
    (different : B ≠ D) {v w : V} (hv : v ∈ B) (hw : w ∈ D) :
    ¬ bidirected v w := by
  intro edge
  let p := merge base bidirected
  have same := merge_edges_together base bidirected
    ⟨v, p.subset inB hv⟩ ⟨w, p.subset inD hw⟩ edge
  exact different ((p.part_eq_of_mem inB hv).symm.trans (same.trans (p.part_eq_of_mem inD hw)))

theorem merged_cartesian {Value : V → Type*} {event : Row active Value → Prop}
    (cartesian : Cartesian event base) : Cartesian event (merge base bidirected) :=
  cartesian_coarsening cartesian (base_refines_merge base bidirected)

#print axioms parts_eq_iff_connected
#print axioms merge_refines
#print axioms no_edge_between_distinct_blocks
#print axioms merged_cartesian

end CtfLean.BidirectedCartesianMerge
