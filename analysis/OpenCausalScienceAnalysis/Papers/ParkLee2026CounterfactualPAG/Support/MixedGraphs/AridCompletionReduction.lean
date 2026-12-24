import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGMarkSchedule
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ProjectionMConnection
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteProjectionCover

/-! Reduce nested invariance for a diagram containing its projected MAG
to the published properties of maximal arid projection and a positive
binary dependence witness on one edge. -/

namespace CtfLean.AridCompletionReduction

open BowDownward LatentProjection MSeparation MaximalProjectionCompletion
open MAGMarkExtension LEGMarkSchedule FiniteProjectionCover ProjectionMConnection

variable {V : Type} {diagram mag arid : Diagram V}

/-- The structural facts of maximal arid projection used in the proof. -/
structure AridGraphProperties (source arid : Diagram V) : Prop where
  keepsAdjacency : ∀ x y, GraphAdj source x y → GraphAdj arid x y
  keepsArrows : Subrel source.directed arid.directed
  sameAncestry : ∀ x y, Ancestor source.directed x y ↔ Ancestor arid.directed x y
  noBow : ∀ x y, arid.directed x y → ¬ Spouses arid x y

private theorem spouse_symm {g : Diagram V} {x y : V} (edge : Spouses g x y) : Spouses g y x :=
  edge.elim Or.inr Or.inl

private theorem original_adjacent {g h : Diagram V} (includes : Includes g h) {x y : V} :
    GraphAdj g x y → GraphAdj h x y := by
  rintro (direct | reverse | pair)
  · exact .inl (includes.1 direct)
  · exact .inr (.inl (includes.1 reverse))
  · exact .inr (.inr (pair.imp (fun e => includes.2 e) (fun e => includes.2 e)))

/-- Once separation is respected by the positive binary nested model
and one edge of the arid diagram can generate dependence, the arid
projection and the MAG have exactly the same marks. -/
theorem arid_projection_marks_of_contained_MAG {BinaryTable : Type}
    (acyclic : Acyclic diagram) (magical : BaseMAG mag) (projection : ProjectsTo diagram mag)
    (contains : Includes mag diagram) (properties : AridGraphProperties diagram arid)
    (binaryNested : Diagram V → BinaryTable → Prop)
    (CI : BinaryTable → V → V → (V → Prop) → Prop)
    (preservesBinaryNested : ∀ table, binaryNested diagram table ↔ binaryNested arid table)
    (nestedSatisfiesMAGSeparation : ∀ table, binaryNested diagram table →
      ∀ s t condition, s ≠ t → ¬ condition s → ¬ condition t →
        MSeparated mag condition s t → CI table s t condition)
    (edgeWitness : ∀ s t, GraphAdj arid s t →
      ∀ condition, s ≠ t → ¬ condition s → ¬ condition t →
        ∃ table, binaryNested arid table ∧ ¬ CI table s t condition)
    (aridNoLoops : ∀ x, ¬ GraphAdj arid x x) :
    SameMarkedEdges arid mag := by
  have paths (s t : V) : Ancestor arid.directed s t ↔ Ancestor mag.directed s t :=
    (properties.sameAncestry s t).symm.trans (projection_ancestry_iff acyclic projection s t)
  have adjacency (s t : V) : GraphAdj arid s t ↔ GraphAdj mag s t := by
    refine ⟨?_, fun edge => properties.keepsAdjacency _ _ (original_adjacent contains edge)⟩
    intro edge
    apply Classical.byContradiction
    intro absent
    let sep := AncestorSeparator mag s t
    have unequal : s ≠ t := fun eq => aridNoLoops s (eq.symm ▸ edge)
    have noS : ¬ sep s := fun marked => marked.2.1 rfl
    have noT : ¬ sep t := fun marked => marked.2.2 rfl
    obtain ⟨table, pos, dependent⟩ := edgeWitness s t edge sep unequal noS noT
    exact dependent (nestedSatisfiesMAGSeparation table ((preservesBinaryNested table).mpr pos) s t sep
      unequal noS noT (baseMAG_ancestor_separator magical absent))
  have keepsDirected {s t : V} (edge : mag.directed s t) : arid.directed s t :=
    properties.keepsArrows (contains.1 edge)
  have ofAridDirected {s t : V} (edge : arid.directed s t) : mag.directed s t := by
    have reaches := (paths s t).mp (.tail (.refl s) edge)
    rcases (adjacency s t).mp (.inl edge) with forward | backward | spouse
    · exact forward
    · exact (magical.acyclic _ _ backward reaches).elim
    · exact ((magical.ancestral _ _ spouse).1 reaches).elim
  refine ⟨fun _ _ => ⟨ofAridDirected, keepsDirected⟩, ?_⟩
  intro s t
  constructor
  · intro pair
    rcases (adjacency s t).mp (.inr (.inr pair)) with forward | backward | originalSpouse
    · exact (properties.noBow _ _ (keepsDirected forward) pair).elim
    · exact (properties.noBow _ _ (keepsDirected backward) (spouse_symm pair)).elim
    · exact originalSpouse
  · intro pair
    rcases (adjacency s t).mpr (.inr (.inr pair)) with forward | backward | spouse
    · exact ((magical.ancestral s t pair).1 ((paths s t).mp (.tail (.refl s) forward))).elim
    · exact ((magical.ancestral s t pair).2 ((paths t s).mp (.tail (.refl t) backward))).elim
    · exact spouse

theorem original_alphabet_nested_equality_from_arid_marks {ObservedTable : Type}
    (nested : Diagram V → ObservedTable → Prop) (same : SameMarkedEdges arid mag)
    (preservesOriginalNested : ∀ table, nested diagram table ↔ nested arid table)
    (respectsMarkedEdges : ∀ g h, SameMarkedEdges g h → ∀ table, nested g table ↔ nested h table)
    (table : ObservedTable) : nested diagram table ↔ nested mag table :=
  (preservesOriginalNested table).trans (respectsMarkedEdges arid mag same table)

#print axioms arid_projection_marks_of_contained_MAG
#print axioms original_alphabet_nested_equality_from_arid_marks

end CtfLean.AridCompletionReduction
