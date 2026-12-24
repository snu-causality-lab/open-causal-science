import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PreferredCliqueOrientation
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RecordedAugmentationMaximality

/-! Arrowhead completeness of exhausted R0–R4 on finite directed/bidirected MAGs. -/

namespace CtfLean.SaturatedArrowheadCompleteness

open BowDownward LatentProjection MaximalProjectionCompletion FiniteExogenous
open LEGMarkSelection LEGMarkEquivalence OrientationRuleRun OrientationRuleSaturation
open SaturatedCompletionEquivalence RecordedCircleCompletion RecordedCircleOrientation
open PreferredCliqueOrientation RecordedAugmentationMaximality

variable {V : Type} {base : Diagram V} {marks : Marks V}

theorem recorded_circle_tail_extensions (mag : BaseMAG base) (finite : Enumerated V)
    (run : OrientationRun base marks) (sat : Saturated base marks) : CircleTailExtensions base marks := by
  obtain ⟨circle, dag, pure, circleSkeleton, _, noCollider⟩ :=
    recorded_circle_has_collider_free_DAG_orientation mag finite run sat
  have assemble {orientation : Diagram V} (isDag : BaseMAG orientation)
      (onlyDirected : ∀ x y, ¬ orientation.bidirected x y)
      (sameCircle : ∀ x y, GraphAdj (recordedCircleSubdiagram base marks) x y ↔ GraphAdj orientation x y)
      (noNewCollider : ∀ x y z, ¬ UnshieldedCollider orientation x y z) {x y : V}
      (arrow : (completeRecorded base marks orientation).directed y x) :
      ∃ completion, BaseMAG completion ∧
        (∀ a b, GraphAdj base a b ↔ GraphAdj completion a b) ∧
        (∀ a b c, UnshieldedCollider base a b c ↔ UnshieldedCollider completion a b c) ∧
        SaturatedMarkDiscrimination.RespectsMarks marks completion ∧ completion.directed y x :=
    ⟨completeRecorded base marks orientation,
      recorded_circle_completion_is_MAG mag finite run sat (fun _ _ e => isDag.acyclic _ _ e)
        onlyDirected sameCircle,
      complete_recorded_skeleton onlyDirected sameCircle,
      complete_recorded_same_unshielded mag run sat onlyDirected sameCircle noNewCollider,
      complete_recorded_respects_marks mag run,arrow⟩
  intro x y edge thisCircle
  by_cases atOther : marks.heads y x
  · exact assemble dag pure circleSkeleton noCollider
      (complete_recorded_reflects_headed_circle edge thisCircle atOther)
  · have together : BothCircles marks x y := ⟨thisCircle.1,atOther⟩
    have adjacent : GraphAdj circle y x :=
      (circleSkeleton y x).mp ((recorded_circle_skeleton y x).mpr
        ⟨edge.elim (fun ab => .inr (.inl ab)) (fun other =>
          other.elim Or.inl (fun pair => .inr (.inr (pair.elim Or.inr Or.inl)))),
          together.2,together.1⟩)
    obtain ⟨oriented, newDAG, newPure, preserves, newColliders, direction⟩ :=
      collider_free_orientation_with_designated_arrow finite dag pure noCollider adjacent
    exact assemble newDAG newPure (fun a b => (circleSkeleton a b).trans (preserves a b)) newColliders
      (complete_recorded_reflects_circle_edge edge together direction)

/-- Exhausted R0–R4 records every invariant arrowhead of a finite MAG.
Each missing head on a circular endpoint has an equivalent tail witness. -/
theorem finite_MAG_exhausted_arrowhead_complete (mag : BaseMAG base) (finite : Enumerated V) :
    ExhaustedArrowheadComplete base :=
  exhausted_arrowhead_complete_of_circle_tail_extensions mag
    (fun _ run sat => recorded_circle_tail_extensions mag finite run sat)

#print axioms finite_MAG_exhausted_arrowhead_complete

end CtfLean.SaturatedArrowheadCompleteness
