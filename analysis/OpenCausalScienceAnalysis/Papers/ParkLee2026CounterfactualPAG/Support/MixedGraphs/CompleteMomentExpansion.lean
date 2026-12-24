import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CompleteMomentLabels
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ConnectedMomentExpansion

/-!
Specialize the matching-label expansion to the complete dependent label
family and index the result by partitions of the requested active vertices.
-/

namespace CtfLean.CompleteMomentExpansion

open CompleteMomentLabels ConnectedMomentExpansion BlockPartitionWeights BlockSelectionExpansion EdgeSignMoments
open scoped BigOperators

variable {Vertex : Type*} {Basis : Vertex → Type*} {admissible : Finset Vertex → Prop}
variable [DecidableEq Vertex]
variable (active : Finset Vertex)

abbrev siteVertex (active : Finset Vertex) : ↥active → Vertex := Subtype.val

private theorem active_image : Finset.univ.image (siteVertex active) = active := by
  ext v
  constructor
  · intro inImage
    obtain ⟨site, _, rfl⟩ := Finset.mem_image.mp inImage
    exact site.property
  · intro inActive
    exact Finset.mem_image.mpr ⟨⟨v, inActive⟩, Finset.mem_univ _, rfl⟩

def AdmissiblePartition (admissible : Finset Vertex → Prop) (active : Finset Vertex)
    (pieces : Finset (Finset Vertex)) : Prop :=
  LabeledPartition pieces id active ∧ ∀ piece ∈ pieces, admissible piece

variable (defaultBasis : (v : Vertex) → Basis v)
variable (requested : (site : ↥active) → Basis site.val)

abbrev HasMatchingLabels (labels : Finset (Label admissible Basis)) : Prop :=
  MatchedPartition (siteVertex active) vertices (compatible defaultBasis requested) labels

private theorem label_within_active {labels : Finset (Label admissible Basis)}
    (matching : HasMatchingLabels active defaultBasis requested labels)
    (label : Label admissible Basis) (included : label ∈ labels) :
    vertices label ⊆ active := by
  intro v inLabel
  have inImage := (matching.1.2.2 v).mpr ⟨label, included, inLabel⟩
  simpa only [active_image active] using inImage

private theorem same_vertices_same_label {left right : Finset (Label admissible Basis)}
    (matchLeft : HasMatchingLabels active defaultBasis requested left)
    (matchRight : HasMatchingLabels active defaultBasis requested right)
    {x y : Label admissible Basis} (inLeft : x ∈ left) (inRight : y ∈ right)
    (same_vertices : vertices x = vertices y) : x = y :=
  matching_labels_unique defaultBasis active requested x y same_vertices
    (label_within_active active defaultBasis requested matchLeft x inLeft)
    (fun site inBlock => matchLeft.2 site x inLeft inBlock)
    (fun site inBlock => matchRight.2 site y inRight inBlock)

theorem forget_labels_gives_partition {labels : Finset (Label admissible Basis)}
    (matching : HasMatchingLabels active defaultBasis requested labels) :
    AdmissiblePartition admissible active (labels.image vertices) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro piece hPiece
    obtain ⟨label, inLabels, rfl⟩ := Finset.mem_image.mp hPiece
    exact matching.1.1 label inLabels
  · intro left hLeft right hRight distinct
    obtain ⟨l, inLabelsL, rfl⟩ := Finset.mem_image.mp hLeft
    obtain ⟨r, inLabelsR, rfl⟩ := Finset.mem_image.mp hRight
    exact matching.1.2.1 l inLabelsL r inLabelsR (fun same => distinct (congrArg vertices same))
  · intro v
    rw [← active_image active, matching.1.2.2 v]
    constructor
    · rintro ⟨label, inLabels, inBlock⟩
      exact ⟨vertices label, Finset.mem_image_of_mem vertices inLabels, inBlock⟩
    · rintro ⟨piece, inPieces, inBlock⟩
      obtain ⟨label, inLabels, rfl⟩ := Finset.mem_image.mp inPieces
      exact ⟨label, inLabels, inBlock⟩
  · intro piece hPiece
    obtain ⟨label, _, rfl⟩ := Finset.mem_image.mp hPiece
    exact label_admissible label

omit [DecidableEq Vertex] in
private theorem partition_piece_within {pieces : Finset (Finset Vertex)}
    (part : AdmissiblePartition admissible active pieces) (piece : ↥pieces) :
    piece.val ⊆ active :=
  fun _ inPiece => (part.1.2.2 _).mpr ⟨piece.val, piece.property, inPiece⟩

def labelForPiece {pieces : Finset (Finset Vertex)}
    (part : AdmissiblePartition admissible active pieces) (piece : ↥pieces) : Label admissible Basis :=
  restrictionLabel active requested ⟨piece.val, part.2 piece.val piece.property⟩
    (partition_piece_within active part piece)

private theorem labels_for_partition [DecidableEq (Label admissible Basis)] {pieces : Finset (Finset Vertex)}
    (part : AdmissiblePartition admissible active pieces) :
    ∃ labels : Finset (Label admissible Basis),
      HasMatchingLabels active defaultBasis requested labels ∧ labels.image vertices = pieces := by
  apply label_partition_from_matching_configurations (siteVertex active) vertices
    (compatible defaultBasis requested) pieces
  · simpa only [active_image active] using part.1
  · intro piece inPieces
    let p : ↥pieces := ⟨piece, inPieces⟩
    refine ⟨labelForPiece active requested part p, rfl, ?_⟩
    intro site inBlock
    apply restrictionLabel_compatible
    exact inBlock

/-- Forgetting the label leaves exactly the admissible partitions of the
requested active vertices, because the local basis indices fix every label. -/
noncomputable def matching_partition_equiv [DecidableEq (Label admissible Basis)] :
    {labels : Finset (Label admissible Basis) // HasMatchingLabels active defaultBasis requested labels} ≃
      {pieces : Finset (Finset Vertex) // AdmissiblePartition admissible active pieces} := by
  let forget (l : {labels : Finset (Label admissible Basis) // HasMatchingLabels active defaultBasis requested labels}) :
      {pieces : Finset (Finset Vertex) // AdmissiblePartition admissible active pieces} :=
    ⟨l.val.image vertices, forget_labels_gives_partition active defaultBasis requested l.property⟩
  refine Equiv.ofBijective forget ⟨?_, ?_⟩
  · intro left right equality
    apply Subtype.ext
    have images : left.val.image vertices = right.val.image vertices := congrArg Subtype.val equality
    have one_side (a b : {labels : Finset (Label admissible Basis) // HasMatchingLabels active defaultBasis requested labels})
        (same_image : a.val.image vertices = b.val.image vertices) : a.val ⊆ b.val := by
      intro label inA
      have block_in_image := Finset.mem_image_of_mem vertices inA
      rw [same_image] at block_in_image
      obtain ⟨another, inB, same⟩ := Finset.mem_image.mp block_in_image
      have identical := same_vertices_same_label active defaultBasis requested a.property b.property
        inA inB same.symm
      exact identical.symm ▸ inB
    exact Finset.Subset.antisymm (one_side left right images) (one_side right left images.symm)
  · intro pieces
    obtain ⟨labels, matching, image⟩ := labels_for_partition active defaultBasis requested pieces.property
    exact ⟨⟨labels, matching⟩, Subtype.ext image⟩

section Weights

variable {K : Type*} [CommMonoid K]

theorem matched_label_product {labels : Finset (Label admissible Basis)}
    (matching : HasMatchingLabels active defaultBasis requested labels)
    (target : Label admissible Basis → K) :
    (∏ label ∈ labels, target label) =
      ∏ piece ∈ (labels.image vertices).attach,
        target (labelForPiece active requested (forget_labels_gives_partition active defaultBasis requested matching) piece) := by
  classical
  let pieces := labels.image vertices
  let part := forget_labels_gives_partition active defaultBasis requested matching
  let weight (block : Finset Vertex) :=
    if present : block ∈ pieces then target (labelForPiece active requested part ⟨block, present⟩) else 1
  have weight_cast (label : Label admissible Basis) (inLabels : label ∈ labels) :
      weight (vertices label) = target label := by
    have present : vertices label ∈ pieces := Finset.mem_image_of_mem vertices inLabels
    simp only [weight, dite_eq_left present]
    apply congrArg target
    apply matching_labels_unique defaultBasis active requested
      (labelForPiece active requested part ⟨vertices label, present⟩) label rfl
    · exact label_within_active active defaultBasis requested matching label inLabels
    · intro site inBlock
      exact restrictionLabel_compatible defaultBasis active requested _ _ site inBlock
    · intro site inBlock
      exact matching.2 site label inLabels inBlock
  calc
    _ = ∏ label ∈ labels, weight (vertices label) :=
      Finset.prod_congr rfl (fun label inLabels => (weight_cast label inLabels).symm)
    _ = ∏ block ∈ pieces, weight block := by
      apply Eq.symm
      exact Finset.prod_image (fun _ hx _ hy same =>
        same_vertices_same_label active defaultBasis requested matching matching hx hy same)
    _ = _ := by
      rw [← Finset.prod_attach]
      apply Finset.prod_congr rfl
      intro piece _
      obtain ⟨piece, membership⟩ := piece
      simp only [weight, dite_eq_left membership]

end Weights

section Moment

variable [Fintype Vertex] [∀ v, Fintype (Basis v)] [DecidableEq (Label admissible Basis)]
variable {K : Type*} [Field K] [CharZero K]
variable (bidirected : Vertex → Vertex → Prop)

/-- The averaged product of conditional centered-dual means, expressed as
one monomial for each admissible partition of the active vertices. -/
theorem mean_eq_admissible_partition_sum
    (connected_blocks : ∀ block, admissible block → Connected bidirected block)
    (coefficient : Vertex → Label admissible Basis → K)
    (zeroOutside : ∀ vertex label, vertex ∉ vertices label → coefficient vertex label = 0)
    (target : Label admissible Basis → K)
    (productOnBlock : ∀ label, (∏ v ∈ vertices label, coefficient v label) = target label) :
    letI : ∀ (site : ↥active) (label : Label admissible Basis), Decidable (compatible defaultBasis requested site label) :=
      fun _ _ => Classical.propDecidable _
    letI : DecidablePred (AdmissiblePartition admissible active) := fun _ => Classical.propDecidable _
    fieldFairMean (fun bits =>
      ∏ site : ↥active, ∑ label : Label admissible Basis,
        (if compatible defaultBasis requested site label then coefficient site.val label else 0) *
          (chosenSign (packedEndpoints bidirected) (packedLabel bidirected) site.val label bits : K)) =
      ∑ partition : {pieces : Finset (Finset Vertex) // AdmissiblePartition admissible active pieces},
        ∏ piece ∈ partition.val.attach, target (labelForPiece active requested partition.property piece) := by
  classical
  have endpoints (e : Fin (Fintype.card (EdgeRoot bidirected admissible Basis))) :
      (packedEndpoints bidirected e).1 ∈ vertices (packedLabel bidirected e) ∧
      (packedEndpoints bidirected e).2 ∈ vertices (packedLabel bidirected e) := by
    have scope := packed_endpoint_scope bidirected e
    exact ⟨scope.1, scope.2.1⟩
  rw [mean_eq_matched_partition_sum (packedEndpoints bidirected) (packedLabel bidirected)
    (siteVertex active) Subtype.val_injective vertices endpoints
    (packed_labels_connected bidirected connected_blocks)
    coefficient zeroOutside target productOnBlock (compatible defaultBasis requested)]
  let equiv := matching_partition_equiv (admissible := admissible) active defaultBasis requested
  exact Finset.sum_equiv equiv (fun _ => by simp)
    (fun labels _ => matched_label_product active defaultBasis requested labels.property target)

end Moment

#print axioms matching_partition_equiv
#print axioms mean_eq_admissible_partition_sum

end CtfLean.CompleteMomentExpansion
