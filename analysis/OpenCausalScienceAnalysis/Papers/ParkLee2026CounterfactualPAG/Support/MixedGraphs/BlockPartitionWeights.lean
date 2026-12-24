import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.BlockSelectionExpansion

/-! The shape and monomial weight of a whole-block choice in the finite
mixed-moment expansion. -/

namespace CtfLean.BlockPartitionWeights

open CtfLean.BlockSelectionExpansion
open scoped BigOperators

variable {Vertex Label Site : Type*} [DecidableEq Vertex] [DecidableEq Label]
variable [Fintype Site]

def usedLabels (choice : Site → Label) : Finset Label :=
  Finset.univ.image choice

def LabeledPartition (labels : Finset Label) (block : Label → Finset Vertex)
    (active : Finset Vertex) : Prop :=
  (∀ key ∈ labels, (block key).Nonempty) ∧
  (∀ first ∈ labels, ∀ second ∈ labels, first ≠ second → Disjoint (block first) (block second)) ∧
  (∀ v, v ∈ active ↔ ∃ key ∈ labels, v ∈ block key)

private theorem mem_choiceFiber (place : Site → Vertex) (choice : Site → Label)
    (key : Label) (v : Vertex) :
    v ∈ choiceFiber place choice key ↔ ∃ site, choice site = key ∧ place site = v := by
  simp only [choiceFiber, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

theorem whole_choice_fiber (place : Site → Vertex) (choice : Site → Label)
    (block : Label → Finset Vertex)
    (inside : ∀ site, place site ∈ block (choice site))
    (whole : WholeSelection (choiceFiber place choice) block)
    (key : Label) (used : key ∈ usedLabels choice) :
    choiceFiber place choice key = block key := by
  obtain ⟨site, _, label⟩ := Finset.mem_image.mp used
  have active := (mem_choiceFiber place choice key (place site)).mpr ⟨site, label, rfl⟩
  have covers : block key ⊆ choiceFiber place choice key := by
    rcases whole key with empty | covered
    · rw [empty] at active
      exact False.elim (Finset.notMem_empty _ active)
    · exact covered
  apply Finset.Subset.antisymm ?_ covers
  intro v selected
  obtain ⟨s, selected_key, rfl⟩ := (mem_choiceFiber place choice key v).mp selected
  rw [← selected_key]
  exact inside s

theorem surviving_labels_partition (place : Site → Vertex) (distinct : Function.Injective place)
    (choice : Site → Label) (block : Label → Finset Vertex)
    (inside : ∀ site, place site ∈ block (choice site))
    (whole : WholeSelection (choiceFiber place choice) block) :
    LabeledPartition (usedLabels choice) block (Finset.univ.image place) := by
  have fibers (key : Label) (used : key ∈ usedLabels choice) :=
    whole_choice_fiber place choice block inside whole key used
  refine ⟨?_, ?_, ?_⟩
  · intro key used
    obtain ⟨site, _, label⟩ := Finset.mem_image.mp used
    exact ⟨place site, label ▸ inside site⟩
  · intro first used_first second used_second different
    rw [← fibers first used_first, ← fibers second used_second]
    apply Finset.disjoint_left.mpr
    intro v in_first in_second
    obtain ⟨s, first_choice, first_place⟩ := (mem_choiceFiber place choice first v).mp in_first
    obtain ⟨t, second_choice, second_place⟩ := (mem_choiceFiber place choice second v).mp in_second
    have equal := distinct (first_place.trans second_place.symm)
    exact different (first_choice.symm.trans (equal.symm ▸ second_choice))
  · intro v
    constructor
    · intro active
      obtain ⟨site, _, rfl⟩ := Finset.mem_image.mp active
      exact ⟨choice site, Finset.mem_image_of_mem choice (Finset.mem_univ site), inside site⟩
    · rintro ⟨key, used, selected⟩
      rw [← fibers key used] at selected
      obtain ⟨site, _, rfl⟩ := (mem_choiceFiber place choice key v).mp selected
      exact Finset.mem_image_of_mem place (Finset.mem_univ site)

theorem surviving_monomial_eq_block_products {K : Type*} [CommMonoid K]
    (place : Site → Vertex) (distinct : Function.Injective place)
    (choice : Site → Label) (block : Label → Finset Vertex)
    (inside : ∀ site, place site ∈ block (choice site))
    (whole : WholeSelection (choiceFiber place choice) block)
    (coefficient : Vertex → Label → K) (target : Label → K)
    (block_product : ∀ key, (∏ v ∈ block key, coefficient v key) = target key) :
    (∏ site, coefficient (place site) (choice site)) = ∏ key ∈ usedLabels choice, target key := by
  have maps_to : ∀ s ∈ (Finset.univ : Finset Site), choice s ∈ usedLabels choice :=
    fun _ mem => Finset.mem_image_of_mem choice mem
  rw [← Finset.prod_fiberwise_of_maps_to maps_to (fun site => coefficient (place site) (choice site))]
  apply Finset.prod_congr rfl
  intro key used
  rw [← block_product key, ← whole_choice_fiber place choice block inside whole key used]
  unfold choiceFiber
  rw [Finset.prod_image (fun s _ t _ equal => distinct equal)]
  apply Finset.prod_congr rfl
  intro site selected
  rw [(Finset.mem_filter.mp selected).2]

theorem dual_matched_monomial {K : Type*} [CommMonoidWithZero K]
    (place : Site → Vertex) (distinct : Function.Injective place)
    (choice : Site → Label) (block : Label → Finset Vertex)
    (inside : ∀ site, place site ∈ block (choice site))
    (whole : WholeSelection (choiceFiber place choice) block)
    (coefficient : Vertex → Label → K) (target : Label → K)
    (block_product : ∀ key, (∏ v ∈ block key, coefficient v key) = target key)
    (compatible : Site → Prop) [DecidablePred compatible] :
    (∏ site, if compatible site then coefficient (place site) (choice site) else 0) =
      if ∀ site, compatible site then (∏ key ∈ usedLabels choice, target key) else 0 := by
  classical
  by_cases all_match : ∀ site, compatible site
  · rw [ite_eq_left all_match]
    simpa only [all_match, ite_true] using
      surviving_monomial_eq_block_products place distinct choice block inside whole coefficient target block_product
  · rw [ite_eq_right all_match]
    obtain ⟨site, mismatch⟩ := not_forall.mp all_match
    exact Finset.prod_eq_zero (Finset.mem_univ site) (ite_eq_right mismatch)

section MatchedPartitions

variable (place : Site → Vertex) (block : Label → Finset Vertex) (compatible : Site → Label → Prop)

def MatchedChoice (choice : Site → Label) : Prop :=
  (∀ site, place site ∈ block (choice site)) ∧
    WholeSelection (choiceFiber place choice) block ∧ ∀ site, compatible site (choice site)

def MatchedPartition (labels : Finset Label) : Prop :=
  LabeledPartition labels block (Finset.univ.image place) ∧
    ∀ site key, key ∈ labels → place site ∈ block key → compatible site key

private theorem choice_match_partition (distinct : Function.Injective place)
    {choice : Site → Label} (good : MatchedChoice place block compatible choice) :
    MatchedPartition place block compatible (usedLabels choice) := by
  refine ⟨surviving_labels_partition place distinct choice block good.1 good.2.1, ?_⟩
  intro site key used inBlock
  rw [← whole_choice_fiber place choice block good.1 good.2.1 key used] at inBlock
  obtain ⟨s, label, same_place⟩ := (mem_choiceFiber place choice key (place site)).mp inBlock
  have same := distinct same_place
  subst s
  exact label ▸ good.2.2 site

omit [DecidableEq Label] in
private theorem a_label_at_site {labels : Finset Label}
    (partition : LabeledPartition labels block (Finset.univ.image place)) (site : Site) :
    ∃ key ∈ labels, place site ∈ block key :=
  (partition.2.2 (place site)).mp (Finset.mem_image_of_mem place (Finset.mem_univ site))

omit [DecidableEq Label] in
private noncomputable def partitionChoice {labels : Finset Label}
    (partition : LabeledPartition labels block (Finset.univ.image place)) (site : Site) : Label :=
  Classical.choose (a_label_at_site place block partition site)

omit [DecidableEq Label] in
private theorem partitionChoice_spec {labels : Finset Label}
    (partition : LabeledPartition labels block (Finset.univ.image place)) (site : Site) :
    partitionChoice place block partition site ∈ labels ∧
      place site ∈ block (partitionChoice place block partition site) :=
  Classical.choose_spec (a_label_at_site place block partition site)

private theorem partitionChoice_eq {labels : Finset Label}
    (partition : LabeledPartition labels block (Finset.univ.image place))
    (site : Site) (key : Label) (used : key ∈ labels) (member : place site ∈ block key) :
    partitionChoice place block partition site = key := by
  obtain ⟨selected, inside⟩ := partitionChoice_spec place block partition site
  by_cases equal : partitionChoice place block partition site = key
  · exact equal
  · exact False.elim ((Finset.disjoint_left.mp
      (partition.2.1 _ selected key used equal)) inside member)

private theorem partitionChoice_covers {labels : Finset Label}
    (partition : LabeledPartition labels block (Finset.univ.image place))
    (key : Label) (used : key ∈ labels) :
    block key ⊆ choiceFiber place (partitionChoice place block partition) key := by
  intro v inside
  have active := (partition.2.2 v).mpr ⟨key, used, inside⟩
  obtain ⟨site, _, rfl⟩ := Finset.mem_image.mp active
  exact (mem_choiceFiber place _ key _).mpr
    ⟨site, partitionChoice_eq place block partition site key used inside, rfl⟩

private theorem partition_match_choice {labels : Finset Label}
    (good : MatchedPartition place block compatible labels) :
    MatchedChoice place block compatible (partitionChoice place block good.1) := by
  refine ⟨fun site => (partitionChoice_spec place block good.1 site).2, ?_, ?_⟩
  · intro key
    by_cases used : key ∈ labels
    · exact Or.inr (partitionChoice_covers place block good.1 key used)
    · left
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v active
      obtain ⟨site, label, _⟩ := (mem_choiceFiber place _ key v).mp active
      exact used (label ▸ (partitionChoice_spec place block good.1 site).1)
  · intro site
    obtain ⟨used, inside⟩ := partitionChoice_spec place block good.1 site
    exact good.2 site _ used inside

private theorem usedLabels_partitionChoice {labels : Finset Label}
    (partition : LabeledPartition labels block (Finset.univ.image place)) :
    usedLabels (partitionChoice place block partition) = labels := by
  ext key
  constructor
  · intro used
    obtain ⟨site, _, label⟩ := Finset.mem_image.mp used
    exact label ▸ (partitionChoice_spec place block partition site).1
  · intro used
    obtain ⟨v, inBlock⟩ := partition.1 key used
    have chosen := partitionChoice_covers place block partition key used inBlock
    obtain ⟨site, label, _⟩ := (mem_choiceFiber place _ key v).mp chosen
    exact Finset.mem_image.mpr ⟨site, Finset.mem_univ _, label⟩

/-- Valid choices of a single matching label at each active site are in
bijection with partitions of the active sites into matching labeled blocks. -/
noncomputable def matched_choice_equiv_partition (distinct : Function.Injective place) :
    {choice : Site → Label // MatchedChoice place block compatible choice} ≃
      {labels : Finset Label // MatchedPartition place block compatible labels} where
  toFun choice := ⟨usedLabels choice.val, choice_match_partition place block compatible distinct choice.property⟩
  invFun partition :=
    ⟨partitionChoice place block partition.property.1, partition_match_choice place block compatible partition.property⟩
  left_inv choice := by
    apply Subtype.ext
    funext site
    exact partitionChoice_eq place block
      (choice_match_partition place block compatible distinct choice.property).1 site _
      (Finset.mem_image_of_mem choice.val (Finset.mem_univ site)) (choice.property.1 site)
  right_inv partition := Subtype.ext (usedLabels_partitionChoice place block partition.property.1)

omit [DecidableEq Label] in
/-- When a block has at most one configuration matching the requested local
basis indices, forgetting the labels of matching partitions is injective. -/
theorem matched_labels_unique_over_blocks
    (unique : ∀ first second, block first = block second →
      (∀ site, place site ∈ block first → compatible site first) →
      (∀ site, place site ∈ block second → compatible site second) → first = second)
    {left right : Finset Label}
    (left_matching : MatchedPartition place block compatible left)
    (right_matching : MatchedPartition place block compatible right)
    (same_blocks : left.image block = right.image block) : left = right := by
  have one_side (first second : Finset Label)
      (first_matching : MatchedPartition place block compatible first)
      (second_matching : MatchedPartition place block compatible second)
      (same : first.image block = second.image block) : first ⊆ second := by
    intro key used
    have present := Finset.mem_image_of_mem block used
    rw [same] at present
    obtain ⟨other, other_used, eq⟩ := Finset.mem_image.mp present
    have same_key := unique key other eq.symm
      (fun site member => first_matching.2 site key used member)
      (fun site member => second_matching.2 site other other_used member)
    exact same_key.symm ▸ other_used
  exact Finset.Subset.antisymm (one_side left right left_matching right_matching same_blocks)
    (one_side right left right_matching left_matching same_blocks.symm)

/-- If every block of an unlabeled partition has a matching configuration,
the partition can be labeled without changing its blocks. -/
theorem label_partition_from_matching_configurations
    (pieces : Finset (Finset Vertex))
    (partition : LabeledPartition pieces id (Finset.univ.image place))
    (available : ∀ piece ∈ pieces, ∃ key, block key = piece ∧
      ∀ site, place site ∈ piece → compatible site key) :
    ∃ labels, MatchedPartition place block compatible labels ∧ labels.image block = pieces := by
  classical
  let keyFor (piece : {piece // piece ∈ pieces}) :=
    Classical.choose (available piece.val piece.property)
  have key_spec (piece : {piece // piece ∈ pieces}) :
      block (keyFor piece) = piece.val ∧ ∀ site, place site ∈ piece.val → compatible site (keyFor piece) :=
    Classical.choose_spec (available piece.val piece.property)
  let labels := pieces.attach.image keyFor
  have used (piece : {piece // piece ∈ pieces}) : keyFor piece ∈ labels :=
    Finset.mem_image_of_mem keyFor (Finset.mem_attach _ _)
  have origin (key : Label) (selected : key ∈ labels) :
      ∃ piece : {piece // piece ∈ pieces}, keyFor piece = key := by
    obtain ⟨piece, _, same⟩ := Finset.mem_image.mp selected
    exact ⟨piece, same⟩
  refine ⟨labels, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro key selected
    obtain ⟨piece, rfl⟩ := origin key selected
    rw [(key_spec piece).1]
    exact partition.1 _ piece.property
  · intro first hFirst second hSecond different
    obtain ⟨firstPiece, rfl⟩ := origin first hFirst
    obtain ⟨secondPiece, rfl⟩ := origin second hSecond
    have distinct_pieces : firstPiece.val ≠ secondPiece.val :=
      fun same => different (congrArg keyFor (Subtype.ext same))
    rw [(key_spec firstPiece).1, (key_spec secondPiece).1]
    exact partition.2.1 _ firstPiece.property _ secondPiece.property distinct_pieces
  · intro v
    constructor
    · intro active
      obtain ⟨piece, inPieces, hv⟩ := (partition.2.2 v).mp active
      let p : {piece // piece ∈ pieces} := ⟨piece, inPieces⟩
      exact ⟨keyFor p, used p, (key_spec p).1.symm ▸ hv⟩
    · rintro ⟨key, selected, hv⟩
      obtain ⟨piece, rfl⟩ := origin key selected
      exact (partition.2.2 v).mpr ⟨piece.val, piece.property, (key_spec piece).1 ▸ hv⟩
  · intro site key selected member
    obtain ⟨piece, rfl⟩ := origin key selected
    exact (key_spec piece).2 site ((key_spec piece).1 ▸ member)
  · ext piece
    constructor
    · intro picked
      obtain ⟨key, selected, same⟩ := Finset.mem_image.mp picked
      obtain ⟨p, rfl⟩ := origin key selected
      exact ((key_spec p).1.symm.trans same) ▸ p.property
    · intro hp
      let p : {piece // piece ∈ pieces} := ⟨piece, hp⟩
      exact Finset.mem_image.mpr ⟨keyFor p, used p, (key_spec p).1⟩

end MatchedPartitions

#print axioms surviving_labels_partition
#print axioms surviving_monomial_eq_block_products
#print axioms dual_matched_monomial
#print axioms matched_choice_equiv_partition
#print axioms matched_labels_unique_over_blocks
#print axioms label_partition_from_matching_configurations

end CtfLean.BlockPartitionWeights
