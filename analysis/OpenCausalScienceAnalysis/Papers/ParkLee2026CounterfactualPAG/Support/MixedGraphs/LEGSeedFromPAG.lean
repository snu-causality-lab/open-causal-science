import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SaturatedArrowheadCompleteness
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGLoyalReversalWalk

/-! Complete the heads of a valid no-selection PAG using any
collider-free DAG orientation of its circle–circle subgraph. -/

namespace CtfLean.LEGSeedFromPAG

open BowDownward LatentProjection FiniteExogenous MSeparation
open LEGMarkSelection LEGMarkEquivalence MaximalProjectionCompletion
open OrientationRuleRun OrientationRuleSaturation SaturatedArrowheadCompleteness
open LoyalMAGCompletion RecordedCircleCompletion RecordedAugmentationMaximality SaturatedCompletionEquivalence
open PAGLoyalReversalWalk

variable {V : Type} {base : Diagram V}

theorem valid_circle_completion (mag : BaseMAG base) (finite : Enumerated V) :
    ValidCircleCompletion base := by
  intro circle circleMAG pure circleSkeleton colliderFree
  obtain ⟨marks, ran, saturated⟩ := exhaustive_orientation_run_exists finite base
  have complete := finite_MAG_exhausted_arrowhead_complete mag finite marks ran saturated
  have sound := (orientation_run_marks_sound mag ran).1
  have sameHeads : marks.heads = InvariantHead base :=
    funext fun x => funext fun y => propext ⟨sound x y, complete x y⟩
  have sameCircle : recordedCircleSubdiagram base marks = circleSubdiagram base := by
    unfold recordedCircleSubdiagram circleSubdiagram BothCircles CirclePair
    rw [sameHeads]
  have sameComplete : completeRecorded base marks circle = completeWith base circle := by
    unfold completeRecorded completeWith BothCircles CirclePair
    rw [sameHeads]
  have skeleton : ∀ x y, GraphAdj (recordedCircleSubdiagram base marks) x y ↔ GraphAdj circle x y :=
    sameCircle.symm ▸ circleSkeleton
  have isMAG := recorded_circle_completion_is_MAG mag finite ran saturated
    (fun _ _ arrow => circleMAG.acyclic _ _ arrow) pure skeleton
  have equivalent := saturated_mark_completion_markov_equivalent mag isMAG ran saturated
    (complete_recorded_skeleton pure skeleton) (complete_recorded_same_unshielded mag ran saturated pure skeleton colliderFree)
    (complete_recorded_respects_marks mag ran)
  rw [← sameComplete]
  exact ⟨isMAG,equivalent⟩

theorem completed_PAG_seed_is_leg (mag : BaseMAG base) (finite : Enumerated V)
    (circle : Diagram V) (circleMAG : BaseMAG circle)
    (pure : ∀ x y, ¬ circle.bidirected x y)
    (circleSkeleton : ∀ x y, GraphAdj (circleSubdiagram base) x y ↔ GraphAdj circle x y)
    (colliderFree : ∀ x y z, ¬ UnshieldedCollider circle x y z) :
    LoyalRepresentative base (completeWith base circle) := by
  obtain ⟨completed,equivalent⟩ := valid_circle_completion mag finite circle circleMAG pure circleSkeleton colliderFree
  refine ⟨completed,equivalent, ?_, ?_⟩
  · intro x y spouses candidate candidateMAG same
    exact complete_spouses_are_invariant spouses candidate candidateMAG same
  · intro x y edge
    change GraphAdj base y x ∧ InvariantHead base y x ∧ InvariantHead base x y
    have adjacent : GraphAdj base y x :=
      edge.1.elim (fun forward => .inr (.inl forward)) fun remaining =>
        remaining.elim Or.inl (fun pair => .inr (.inr (pair.elim Or.inr Or.inl)))
    exact ⟨adjacent, edge.2.2, edge.2.1⟩

#print axioms valid_circle_completion
#print axioms completed_PAG_seed_is_leg

end CtfLean.LEGSeedFromPAG
