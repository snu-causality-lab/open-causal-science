import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CombinatorialCumulants
import Mathlib.Data.Fintype.BigOperators

/-! Vanishing of a mixed cumulant across a split whose moments factorize.
The proof reindexes partitions whose blocks stay on one side and then uses
uniqueness by induction over the size of the active set. -/

namespace CtfLean.DisconnectedCumulants

open CombinatorialCumulants
open scoped BigOperators

variable {V K : Type} {Basis : V → Type} [DecidableEq V]
variable {active keep : Finset V}

def SameSide (keep B : Finset V) : Prop :=
  B ⊆ keep ∨ Disjoint B keep

private def Aligned (keep : Finset V) (p : Partition active) : Prop :=
  ∀ B ∈ p.val, SameSide keep B

private theorem in_left (p : Partition (active ∩ keep)) {B : Finset V} (h : B ∈ p.val) :
    B ⊆ keep :=
  (part_subset p ⟨B, h⟩).trans Finset.inter_subset_right

private theorem in_right (q : Partition (active \ keep)) {B : Finset V} (h : B ∈ q.val) :
    Disjoint B keep :=
  Finset.disjoint_left.mpr
    (fun _ inB inKeep => (Finset.mem_sdiff.mp (part_subset q ⟨B, h⟩ inB)).2 inKeep)

private theorem parts_disjoint (p : Partition (active ∩ keep)) (q : Partition (active \ keep)) :
    Disjoint p.val q.val := by
  apply Finset.disjoint_left.mpr
  intro B inP inQ
  obtain ⟨v, inB⟩ := p.property.1 B inP
  exact Finset.disjoint_left.mp (in_right q inQ) inB (in_left p inP inB)

private def combine (p : Partition (active ∩ keep)) (q : Partition (active \ keep)) :
    Partition active := by
  refine ⟨p.val ∪ q.val, ⟨?_, ?_, ?_⟩⟩
  · intro B present
    rcases Finset.mem_union.mp present with inP | inQ
    · exact p.property.1 B inP
    · exact q.property.1 B inQ
  · intro B presentB D presentD different
    rcases Finset.mem_union.mp presentB with inPB | inQB
    · rcases Finset.mem_union.mp presentD with inPD | inQD
      · exact p.property.2.1 B inPB D inPD different
      · exact Finset.disjoint_left.mpr
          (fun _ inB inD => Finset.disjoint_left.mp (in_right q inQD) inD (in_left p inPB inB))
    · rcases Finset.mem_union.mp presentD with inPD | inQD
      · exact Finset.disjoint_left.mpr
          (fun _ inB inD => Finset.disjoint_left.mp (in_right q inQB) inB (in_left p inPD inD))
      · exact q.property.2.1 B inQB D inQD different
  · intro v
    constructor
    · intro inActive
      by_cases inKeep : v ∈ keep
      · obtain ⟨B, partP, inB⟩ := (p.property.2.2 v).mp (Finset.mem_inter.mpr ⟨inActive, inKeep⟩)
        exact ⟨B, Finset.mem_union.mpr (Or.inl partP), inB⟩
      · obtain ⟨B, partQ, inB⟩ := (q.property.2.2 v).mp (Finset.mem_sdiff.mpr ⟨inActive, inKeep⟩)
        exact ⟨B, Finset.mem_union.mpr (Or.inr partQ), inB⟩
    · rintro ⟨B, present, inB⟩
      rcases Finset.mem_union.mp present with inP | inQ
      · exact Finset.inter_subset_left (part_subset p ⟨B, inP⟩ inB)
      · exact Finset.sdiff_subset (part_subset q ⟨B, inQ⟩ inB)

private theorem combine_aligned (p : Partition (active ∩ keep)) (q : Partition (active \ keep)) :
    Aligned keep (combine p q) := by
  intro B present
  rcases Finset.mem_union.mp present with inP | inQ
  · exact Or.inl (in_left p inP)
  · exact Or.inr (in_right q inQ)

private noncomputable def leftPartition (p : Partition active) (h : Aligned keep p) :
    Partition (active ∩ keep) := by
  classical
  refine ⟨p.val.filter (· ⊆ keep), ⟨?_, ?_, ?_⟩⟩
  · intro B present
    exact p.property.1 B (Finset.mem_filter.mp present).1
  · intro B presentB D presentD different
    exact p.property.2.1 B (Finset.mem_filter.mp presentB).1
      D (Finset.mem_filter.mp presentD).1 different
  · intro v
    constructor
    · intro member
      have ⟨inActive, inKeep⟩ := Finset.mem_inter.mp member
      obtain ⟨B, present, inB⟩ := (p.property.2.2 v).mp inActive
      rcases h B present with good | opposite
      · exact ⟨B, Finset.mem_filter.mpr ⟨present, good⟩, inB⟩
      · exact False.elim (Finset.disjoint_left.mp opposite inB inKeep)
    · rintro ⟨B, present, inB⟩
      have ⟨inP, all⟩ := Finset.mem_filter.mp present
      exact Finset.mem_inter.mpr ⟨part_subset p ⟨B, inP⟩ inB, all inB⟩

private noncomputable def rightPartition (p : Partition active) (h : Aligned keep p) :
    Partition (active \ keep) := by
  classical
  refine ⟨p.val.filter (fun B => Disjoint B keep), ⟨?_, ?_, ?_⟩⟩
  · intro B present
    exact p.property.1 B (Finset.mem_filter.mp present).1
  · intro B presentB D presentD different
    exact p.property.2.1 B (Finset.mem_filter.mp presentB).1
      D (Finset.mem_filter.mp presentD).1 different
  · intro v
    constructor
    · intro member
      have ⟨inActive, notKeep⟩ := Finset.mem_sdiff.mp member
      obtain ⟨B, present, inB⟩ := (p.property.2.2 v).mp inActive
      rcases h B present with opposite | good
      · exact False.elim (notKeep (opposite inB))
      · exact ⟨B, Finset.mem_filter.mpr ⟨present, good⟩, inB⟩
    · rintro ⟨B, present, inB⟩
      have ⟨inP, good⟩ := Finset.mem_filter.mp present
      exact Finset.mem_sdiff.mpr ⟨part_subset p ⟨B, inP⟩ inB, Finset.disjoint_left.mp good inB⟩

private noncomputable def splitEquiv (active keep : Finset V) :
    Partition (active ∩ keep) × Partition (active \ keep) ≃
      {p : Partition active // Aligned keep p} where
  toFun pair := ⟨combine pair.1 pair.2, combine_aligned pair.1 pair.2⟩
  invFun p := (leftPartition p.val p.property, rightPartition p.val p.property)
  left_inv pair := by
    classical
    obtain ⟨p, q⟩ := pair
    apply Prod.ext
    · apply Subtype.ext
      change (p.val ∪ q.val).filter (· ⊆ keep) = p.val
      ext B
      rw [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨inP | inQ, allow⟩
        · exact inP
        · obtain ⟨v, inB⟩ := q.property.1 B inQ
          exact False.elim (Finset.disjoint_left.mp (in_right q inQ) inB (allow inB))
      · intro inP
        exact ⟨Or.inl inP, in_left p inP⟩
    · apply Subtype.ext
      change (p.val ∪ q.val).filter (fun B => Disjoint B keep) = q.val
      ext B
      rw [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨inP | inQ, allow⟩
        · obtain ⟨v, inB⟩ := p.property.1 B inP
          exact False.elim (Finset.disjoint_left.mp allow inB (in_left p inP inB))
        · exact inQ
      · intro inQ
        exact ⟨Or.inr inQ, in_right q inQ⟩
  right_inv p := by
    classical
    apply Subtype.ext
    apply Subtype.ext
    change p.val.val.filter (· ⊆ keep) ∪ p.val.val.filter (fun B => Disjoint B keep) = p.val.val
    ext B
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro (⟨present, _⟩ | ⟨present, _⟩) <;> exact present
    · intro present
      rcases p.property B present with left | right
      · exact Or.inl ⟨present, left⟩
      · exact Or.inr ⟨present, right⟩

variable [CommRing K]

noncomputable def zeroCross (keep : Finset V) (values : Family Basis K) : Family Basis K :=
  fun block requested => by
    classical
    exact if SameSide keep block then values block requested else 0

omit [DecidableEq V] in
private theorem not_aligned_zero (values : Family Basis K)
    (requested : (v : ↥active) → Basis v.val) (p : Partition active)
    (notAligned : ¬ Aligned keep p) :
    partProduct (zeroCross keep values) requested p = 0 := by
  classical
  obtain ⟨B, present, crosses⟩ : ∃ B ∈ p.val, ¬ SameSide keep B := by
    by_contra all
    apply notAligned
    intro B present
    by_contra crosses
    exact all ⟨B, present, crosses⟩
  unfold partProduct
  apply Finset.prod_eq_zero (i := ⟨B, present⟩) (Finset.mem_attach _ _)
  simp only [zeroCross, ite_eq_right crosses]

private theorem combined_product (values : Family Basis K)
    (requested : (v : ↥active) → Basis v.val)
    (p : Partition (active ∩ keep)) (q : Partition (active \ keep)) :
    partProduct (zeroCross keep values) requested (combine p q) =
      partProduct values (restrictIndices requested Finset.inter_subset_left) p *
      partProduct values (restrictIndices requested Finset.sdiff_subset) q := by
  classical
  let weight (B : Finset V) :=
    if within : B ⊆ active then values B (restrictIndices requested within) else 0
  have left_value :
      (∏ B ∈ p.val, weight B) = partProduct values (restrictIndices requested Finset.inter_subset_left) p := by
    unfold partProduct
    rw [← Finset.prod_attach p.val weight]
    apply Finset.prod_congr rfl
    intro B _
    simp only [weight, dite_eq_left ((part_subset p B).trans Finset.inter_subset_left)]
    rfl
  have right_value :
      (∏ B ∈ q.val, weight B) = partProduct values (restrictIndices requested Finset.sdiff_subset) q := by
    unfold partProduct
    rw [← Finset.prod_attach q.val weight]
    apply Finset.prod_congr rfl
    intro B _
    simp only [weight, dite_eq_left ((part_subset q B).trans Finset.sdiff_subset)]
    rfl
  rw [← left_value, ← right_value, ← Finset.prod_union (parts_disjoint p q)]
  unfold partProduct
  change _ = ∏ B ∈ (combine p q).val, weight B
  rw [← Finset.prod_attach (combine p q).val weight]
  apply Finset.prod_congr rfl
  intro B _
  simp only [zeroCross, ite_eq_left (combine_aligned p q B.val B.property), weight,
    dite_eq_left (part_subset (combine p q) B)]

variable [Fintype V]

/-- Reindex the nonzero partition terms by the two independent partitions. -/
theorem partitionMoment_zeroCross (values : Family Basis K) (active keep : Finset V)
    (requested : (v : ↥active) → Basis v.val) :
    partitionMoment (zeroCross keep values) active requested =
      partitionMoment values (active ∩ keep) (restrictIndices requested Finset.inter_subset_left) *
      partitionMoment values (active \ keep) (restrictIndices requested Finset.sdiff_subset) := by
  classical
  unfold partitionMoment
  rw [← Fintype.sum_subtype_add_sum_subtype (Aligned keep)
    (partProduct (zeroCross keep values) requested)]
  have discarded :
      (∑ p : {p : Partition active // ¬ Aligned keep p},
        partProduct (zeroCross keep values) requested p.val) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    exact not_aligned_zero values requested p.val p.property
  rw [discarded, add_zero]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  symm
  apply Finset.sum_equiv (splitEquiv active keep)
  · intro pq
    exact iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)
  · intro pq _
    exact (combined_product values requested pq.1 pq.2).symm

omit [Fintype V] in
private theorem crosses_of_both (left : (active ∩ keep).Nonempty)
    (right : (active \ keep).Nonempty) :
    ¬ SameSide keep active := by
  intro good
  rcases good with within | separated
  · obtain ⟨v, hv⟩ := right
    have ⟨inActive, notKeep⟩ := Finset.mem_sdiff.mp hv
    exact notKeep (within inActive)
  · obtain ⟨v, hv⟩ := left
    have ⟨inActive, inKeep⟩ := Finset.mem_inter.mp hv
    exact Finset.disjoint_left.mp separated inActive inKeep

/-- If every mixed submoment factors across the same split, the cumulant
on the original active set vanishes whenever both sides are nonempty. -/
theorem cumulant_zero_of_split_moments
    (moments : Family Basis K) (active keep : Finset V)
    (requested : (v : ↥active) → Basis v.val)
    (left : (active ∩ keep).Nonempty) (right : (active \ keep).Nonempty)
    (factor : ∀ S ⊆ active, ∀ req : (v : ↥S) → Basis v.val,
      (S ∩ keep).Nonempty → (S \ keep).Nonempty →
      moments S req =
        moments (S ∩ keep) (restrictIndices req Finset.inter_subset_left) *
        moments (S \ keep) (restrictIndices req Finset.sdiff_subset)) :
    cumulants moments active requested = 0 := by
  classical
  let values := cumulants moments
  let masked := zeroCross keep values
  have bySize : ∀ n (S : Finset V), S.card = n → S ⊆ active →
      ∀ req : (v : ↥S) → Basis v.val, values S req = masked S req := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro S hn within req
      by_cases entire : SameSide keep S
      · exact (ite_eq_left entire).symm
      · have leftNonempty : (S ∩ keep).Nonempty := by
          by_contra empty
          apply entire
          apply Or.inr
          exact Finset.disjoint_left.mpr
            (fun v inS inKeep => empty ⟨v, Finset.mem_inter.mpr ⟨inS, inKeep⟩⟩)
        have rightNonempty : (S \ keep).Nonempty := by
          by_contra empty
          apply entire
          apply Or.inl
          intro v inS
          by_contra notKeep
          exact empty ⟨v, Finset.mem_sdiff.mpr ⟨inS, notKeep⟩⟩
        have nonempty : S.Nonempty := leftNonempty.mono Finset.inter_subset_left
        have equalMoments :
            partitionMoment values S req = partitionMoment masked S req := by
          rw [(cumulants_spec moments).2 S req nonempty, partitionMoment_zeroCross,
            (cumulants_spec moments).2 _ _ leftNonempty, (cumulants_spec moments).2 _ _ rightNonempty]
          exact factor S within req leftNonempty rightNonempty
        let main := singlePart S nonempty
        have properParts :
            (∑ p ∈ Finset.univ.erase main, partProduct values req p) =
            ∑ p ∈ Finset.univ.erase main, partProduct masked req p := by
          apply Finset.sum_congr rfl
          intro p present
          unfold partProduct
          apply Finset.prod_congr rfl
          intro B _
          have proper := (Finset.mem_erase.mp present).1
          have smaller := Finset.card_lt_card (part_ssubset_of_ne_single p nonempty proper B)
          exact ih B.val.card (smaller.trans_le hn.le) B.val rfl ((part_subset p B).trans within) _
        unfold partitionMoment at equalMoments
        rw [← Finset.sum_erase_add Finset.univ (partProduct values req) (Finset.mem_univ main),
          ← Finset.sum_erase_add Finset.univ (partProduct masked req) (Finset.mem_univ main),
          properParts, partProduct_single values nonempty, partProduct_single masked nonempty] at equalMoments
        exact add_left_cancel equalMoments
  have eq := bySize active.card active rfl (Finset.Subset.refl _) requested
  exact eq.trans (ite_eq_right (crosses_of_both left right))

#print axioms partitionMoment_zeroCross
#print axioms cumulant_zero_of_split_moments

end CtfLean.DisconnectedCumulants
