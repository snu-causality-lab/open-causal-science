import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvisibleMAGBowProjection
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGCoverMembers
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelInvisibleOrientation

/-! A concrete invisible-arrow augmentation belongs to the existing
full-diagram projection class and its directed parent slots are unchanged. -/

namespace CtfLean.InvisibleMAGBowCompatibility

open BowDownward LatentProjection MaximalProjectionCompletion InvisibleMAGBow InvisibleMAGBowProjection
open MAGMarkExtension LEGResponseRepresentation PAGCoverMembers FiniteProjectionCover FiniteExogenous
open MSeparation PAGBucketReachability PAGParallelInvisibleOrientation

variable {V : Type} {base : Diagram V} {a b : V}

theorem invisible_bow_projects_to (mag : BaseMAG base) (invisible : InvisibleDirectedEdge base a b) :
    ProjectsTo (addBows base (BowAt a b)) base := by
  obtain ⟨adjacent, directed, bidirected⟩ := invisible_bow_dag_projects_back mag invisible
  exact ⟨fun s t => (dagProjectedAdj_iff _ s t).symm.trans (adjacent s t),
    fun s t => (dagProjectedDirected_iff _ s t).symm.trans (directed s t),
    fun s t => (dagProjectedBidirected_iff _ s t).symm.trans (bidirected s t)⟩

/-- The new symmetric spouse relation is compatible with the same MAG
and contains the old graph and the chosen bow. -/
theorem invisible_arrow_has_compatible_bow (mag : BaseMAG base) (invisible : InvisibleDirectedEdge base a b) :
    let bowed := symmetricDiagram (addBows base (BowAt a b))
    CompatibleWith base bowed ∧ Includes base bowed ∧ bowed.bidirected a b := by
  have distinct : a ≠ b := by
    intro equal
    subst b
    exact mag.acyclic a a invisible.1 (.refl a)
  have noLoops (v : V) : ¬ Spouses (addBows base (BowAt a b)) v v := by
    rintro ((old | added) | (old | added))
    · exact (mag.ancestral v v (.inl old)).1 (.refl v)
    · exact distinct (added.1.symm.trans added.2)
    · exact (mag.ancestral v v (.inl old)).1 (.refl v)
    · exact distinct (added.1.symm.trans added.2)
  exact ⟨symmetricDiagram_compatible (fun _ _ arrow => mag.acyclic _ _ arrow) noLoops
      (invisible_bow_projects_to mag invisible),
    ⟨fun _ _ edge => edge, fun _ _ edge => .inl (.inl edge)⟩, .inl (.inr ⟨rfl, rfl⟩)⟩

theorem invisible_arrow_has_maximal_bow_completion (vertices : Enumerated V)
    (mag : BaseMAG base) (invisible : InvisibleDirectedEdge base a b) :
    ∃ diagram, MaximalCompatible (CompatibleWith base) diagram ∧ Includes base diagram ∧
      diagram.bidirected a b ∧ (∀ s t, diagram.directed s t ↔ base.directed s t) := by
  obtain ⟨allowed, included, bow⟩ := invisible_arrow_has_compatible_bow mag invisible
  obtain ⟨diagram, includedInDiagram, maximal⟩ := compatible_maximal_extension vertices (CompatibleWith base) _ allowed
  exact ⟨diagram, maximal, ⟨fun _ _ edge => includedInDiagram.1 (included.1 edge),
    fun _ _ edge => includedInDiagram.2 (included.2 edge)⟩, includedInDiagram.2 bow, maximal_directed_matches_MAG maximal⟩

/-- The model-class interface required by the parallel duplicate proof.
The remaining visibility premise lifts original PAG invisibility to an
actual selected standard MAG of the stated Markov equivalence class. -/
theorem parallel_augmentation_of_MAG_invisibility {Bucket : Type}
    (bucket : V → Bucket) (possible invisible : V → V → Prop)
    (compatible : WorldTerms.Graph V → Prop) (reference : Diagram V)
    (transfer : ∀ graph selected, compatible graph → BucketOrientation bucket possible graph.parent selected →
      ∀ source child, selected source → invisible source child → graph.parent source child →
        ∃ bidirected : V → V → Prop,
          BaseMAG ⟨graph.parent, bidirected⟩ ∧ MarkovEquivalent ⟨graph.parent, bidirected⟩ reference ∧
          InvisibleDirectedEdge ⟨graph.parent, bidirected⟩ source child) :
    InvisibleEdgeAugmentation bucket possible invisible compatible
      (fun graph bidirected => ∃ mag : Diagram V, BaseMAG mag ∧ MarkovEquivalent mag reference ∧
        CompatibleWith mag ⟨graph.parent, bidirected⟩) := by
  intro graph selected allowed standard source child chosen invisibleInput arrow
  obtain ⟨bidirected, valid, equiv, invisibleEdge⟩ :=
    transfer graph selected allowed standard source child chosen invisibleInput arrow
  let baseMAG : Diagram V := ⟨graph.parent, bidirected⟩
  let augmented := symmetricDiagram (addBows baseMAG (BowAt source child))
  obtain ⟨member, _, bow⟩ := invisible_arrow_has_compatible_bow valid invisibleEdge
  exact ⟨augmented.bidirected, ⟨baseMAG, valid, equiv, member⟩, bow⟩

#print axioms invisible_bow_projects_to
#print axioms invisible_arrow_has_maximal_bow_completion
#print axioms parallel_augmentation_of_MAG_invisibility

end CtfLean.InvisibleMAGBowCompatibility
