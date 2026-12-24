import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.BlockPartitionWeights
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
The complete finite label family for the Evidence open realization. A label
is a connected block with one basis index at each vertex of the block. Each
label has its own copies of the induced bidirected edge roots.
-/

namespace CtfLean.CompleteMomentLabels

open EdgeSignMoments BlockSelectionExpansion BlockPartitionWeights

variable {Vertex : Type*} {Basis : Vertex → Type*} {admissible : Finset Vertex → Prop}

abbrev Block (admissible : Finset Vertex → Prop) := {block : Finset Vertex // admissible block}

abbrev Label (admissible : Finset Vertex → Prop) (Basis : Vertex → Type*) :=
  Σ block : Block admissible, (v : ↥block.val) → Basis v.val

noncomputable instance labelFintype [Fintype Vertex] [∀ v, Fintype (Basis v)] :
    Fintype (Label admissible Basis) := by
  classical
  unfold Label Block
  infer_instance

def vertices (label : Label admissible Basis) : Finset Vertex := label.1.val

theorem label_admissible (label : Label admissible Basis) : admissible (vertices label) :=
  label.1.property

section Indices

variable [DecidableEq Vertex]

/-- Outside its block the stored index is unused, since its coefficient is zero. -/
def basisAt (defaultBasis : (v : Vertex) → Basis v) (label : Label admissible Basis)
    (v : Vertex) : Basis v :=
  if member : v ∈ vertices label then label.2 ⟨v, member⟩ else defaultBasis v

def restrictionLabel (active : Finset Vertex) (requested : (v : ↥active) → Basis v.val)
    (block : Block admissible) (within : block.val ⊆ active) : Label admissible Basis :=
  ⟨block, fun v => requested ⟨v.val, within v.property⟩⟩

def compatible (defaultBasis : (v : Vertex) → Basis v) {active : Finset Vertex}
    (requested : (v : ↥active) → Basis v.val) (site : ↥active) (label : Label admissible Basis) : Prop :=
  requested site = basisAt defaultBasis label site.val

omit [DecidableEq Vertex] in
theorem restrictionLabel_block (active : Finset Vertex) (requested : (v : ↥active) → Basis v.val)
    (block : Block admissible) (within : block.val ⊆ active) :
    vertices (restrictionLabel active requested block within) = block.val := rfl

theorem restrictionLabel_compatible (defaultBasis : (v : Vertex) → Basis v) (active : Finset Vertex)
    (requested : (v : ↥active) → Basis v.val) (block : Block admissible) (within : block.val ⊆ active)
    (site : ↥active) (inBlock : site.val ∈ block.val) :
    compatible defaultBasis requested site (restrictionLabel active requested block within) := by
  unfold compatible basisAt
  have inLabel : site.val ∈ vertices (restrictionLabel active requested block within) := inBlock
  rw [dite_eq_left inLabel]
  rfl

theorem label_eq_of_basisAt_agreement (defaultBasis : (v : Vertex) → Basis v)
    (left right : Label admissible Basis) (same_block : vertices left = vertices right)
    (agree : ∀ v ∈ vertices left, basisAt defaultBasis left v = basisAt defaultBasis right v) :
    left = right := by
  obtain ⟨leftBlock, leftIndex⟩ := left
  obtain ⟨rightBlock, rightIndex⟩ := right
  have single_block : leftBlock = rightBlock := Subtype.ext same_block
  subst rightBlock
  have same_functions : leftIndex = rightIndex := by
    funext v
    have inBlock : v.val ∈ vertices (⟨leftBlock, leftIndex⟩ : Label admissible Basis) := v.property
    have inRight : v.val ∈ vertices (⟨leftBlock, rightIndex⟩ : Label admissible Basis) := v.property
    simpa only [basisAt, dite_eq_left inBlock, dite_eq_left inRight] using agree v.val inBlock
  rw [same_functions]

theorem matching_labels_unique (defaultBasis : (v : Vertex) → Basis v) (active : Finset Vertex)
    (requested : (v : ↥active) → Basis v.val) (left right : Label admissible Basis)
    (same_block : vertices left = vertices right) (within : vertices left ⊆ active)
    (left_matches : ∀ site, site.val ∈ vertices left → compatible defaultBasis requested site left)
    (right_matches : ∀ site, site.val ∈ vertices right → compatible defaultBasis requested site right) :
    left = right := by
  apply label_eq_of_basisAt_agreement defaultBasis left right same_block
  intro v inLeft
  let site : ↥active := ⟨v, within inLeft⟩
  have inRight : site.val ∈ vertices right := same_block ▸ inLeft
  exact (left_matches site inLeft).symm.trans (right_matches site inRight)

/-- The requested indices on the active sites pick exactly one label for
each admissible block contained in those sites. -/
theorem exists_unique_matching_label (defaultBasis : (v : Vertex) → Basis v)
    (active : Finset Vertex) (requested : (v : ↥active) → Basis v.val) (block : Finset Vertex)
    (allowed : admissible block) (within : block ⊆ active) :
    ∃! label : Label admissible Basis,
      vertices label = block ∧ ∀ site, site.val ∈ block → compatible defaultBasis requested site label := by
  let chosen : Label admissible Basis := restrictionLabel active requested ⟨block, allowed⟩ within
  have agreement (site : ↥active) (inBlock : site.val ∈ block) :
      compatible defaultBasis requested site chosen :=
    restrictionLabel_compatible defaultBasis active requested ⟨block, allowed⟩ within site inBlock
  refine ⟨chosen, ⟨rfl, agreement⟩, ?_⟩
  rintro other ⟨same_block, other_matches⟩
  apply matching_labels_unique defaultBasis active requested other chosen same_block
  · rw [same_block]
    exact within
  · intro site inside
    exact other_matches site (same_block ▸ inside)
  · exact agreement

end Indices

section Edges

variable (bidirected : Vertex → Vertex → Prop)

abbrev InducedEdge (block : Finset Vertex) :=
  {ends : Vertex × Vertex //
    ends.1 ∈ block ∧ ends.2 ∈ block ∧ ends.1 ≠ ends.2 ∧ bidirected ends.1 ends.2}

inductive PathIn (block : Finset Vertex) (origin : Vertex) : Vertex → Prop
  | stay : PathIn block origin origin
  | forward (edge : InducedEdge bidirected block) :
      PathIn block origin edge.val.1 → PathIn block origin edge.val.2
  | backward (edge : InducedEdge bidirected block) :
      PathIn block origin edge.val.2 → PathIn block origin edge.val.1

def Connected (block : Finset Vertex) : Prop :=
  block.Nonempty ∧ ∀ v w, v ∈ block → w ∈ block → PathIn bidirected block v w

/-- Roots with the same endpoints but different labels are distinct coordinates. -/
abbrev EdgeRoot (admissible : Finset Vertex → Prop) (Basis : Vertex → Type*) :=
  Σ label : Label admissible Basis, InducedEdge bidirected (vertices label)

noncomputable instance inducedEdgeFintype [Fintype Vertex] (block : Finset Vertex) :
    Fintype (InducedEdge bidirected block) := by
  classical
  unfold InducedEdge
  infer_instance

noncomputable instance edgeRootFintype [Fintype Vertex] [∀ v, Fintype (Basis v)] :
    Fintype (EdgeRoot bidirected admissible Basis) := by
  unfold EdgeRoot
  infer_instance

variable [Fintype Vertex] [∀ v, Fintype (Basis v)]

noncomputable def packIndex :
    EdgeRoot bidirected admissible Basis ≃ Fin (Fintype.card (EdgeRoot bidirected admissible Basis)) :=
  Fintype.equivFin _

noncomputable def packedLabel :
    Fin (Fintype.card (EdgeRoot bidirected admissible Basis)) → Label admissible Basis :=
  fun e => ((packIndex bidirected).symm e).1

noncomputable def packedEndpoints :
    Edges Vertex (Fintype.card (EdgeRoot bidirected admissible Basis)) :=
  fun e => ((packIndex bidirected).symm e).2.val

theorem packed_endpoint_scope (e : Fin (Fintype.card (EdgeRoot bidirected admissible Basis))) :
    (packedEndpoints bidirected e).1 ∈ vertices (packedLabel bidirected e) ∧
      (packedEndpoints bidirected e).2 ∈ vertices (packedLabel bidirected e) ∧
      (packedEndpoints bidirected e).1 ≠ (packedEndpoints bidirected e).2 ∧
      bidirected (packedEndpoints bidirected e).1 (packedEndpoints bidirected e).2 :=
  ((packIndex bidirected (admissible := admissible) (Basis := Basis)).symm e).2.property

theorem reachable_from_packed_roots (label : Label admissible Basis) {origin destination : Vertex}
    (path : PathIn bidirected (vertices label) origin destination) :
    ReachableUsing (packedEndpoints bidirected) (fun e => packedLabel bidirected e = label)
      origin destination := by
  have pack_edge (edge : InducedEdge bidirected (vertices label)) :
      ∃ e, packedLabel bidirected e = label ∧ packedEndpoints bidirected e = edge.val := by
    let root : EdgeRoot bidirected admissible Basis := ⟨label, edge⟩
    refine ⟨packIndex bidirected root, ?_, ?_⟩
    · unfold packedLabel
      rw [Equiv.symm_apply_apply]
    · unfold packedEndpoints
      rw [Equiv.symm_apply_apply]
  induction path with
  | stay => exact .stay
  | forward edge _ ih =>
    obtain ⟨e, name, ends⟩ := pack_edge edge
    have starts : ReachableUsing (packedEndpoints bidirected) (fun e => packedLabel bidirected e = label)
        origin (packedEndpoints bidirected e).1 := by simpa only [ends] using ih
    simpa only [ends] using ReachableUsing.forward e name starts
  | backward edge _ ih =>
    obtain ⟨e, name, ends⟩ := pack_edge edge
    have starts : ReachableUsing (packedEndpoints bidirected) (fun e => packedLabel bidirected e = label)
        origin (packedEndpoints bidirected e).2 := by simpa only [ends] using ih
    simpa only [ends] using ReachableUsing.backward e name starts

theorem packed_labels_connected
    (connected_blocks : ∀ block, admissible block → Connected bidirected block)
    (label : Label admissible Basis) (v w : Vertex) (hv : v ∈ vertices label) (hw : w ∈ vertices label) :
    ReachableUsing (packedEndpoints bidirected) (fun e => packedLabel bidirected e = label) v w :=
  reachable_from_packed_roots bidirected label
    ((connected_blocks (vertices label) (label_admissible label)).2 v w hv hw)

end Edges

#print axioms exists_unique_matching_label
#print axioms packed_endpoint_scope
#print axioms packed_labels_connected

end CtfLean.CompleteMomentLabels
