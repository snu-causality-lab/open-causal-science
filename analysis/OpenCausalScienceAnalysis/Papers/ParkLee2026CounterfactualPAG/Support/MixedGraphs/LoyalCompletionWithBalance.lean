import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.HeadSaturatedMaximality

/-! Loyal representative existence uses only the first head-propagation
clause P1 for the invariant PAG marks. -/

namespace CtfLean.LoyalCompletionWithBalance

open BowDownward LatentProjection MaximalProjectionCompletion
open LoyalMAGCompletion InvariantMarkBalance CircleComponentOrientation
open LoyalCompletionBridge LoyalHeadSaturatedAncestry HeadSaturatedMaximality
open LEGMarkEquivalence LEGMarkSelection LEGMarkSchedule FiniteExogenous
open WorldTerms HiddenElimination ObservedProjection InducedMAG LEGResponseRepresentation

variable {V : Type} {base : Diagram V}

theorem head_saturated_maximal_of_balance (mag : BaseMAG base) (finite : Enumerated V)
    (balance : InvariantHeadBalance base) : HeadSaturatedMaximal base := by
  have sourceAcyclic : Acyclic (circleSubdiagram base) := by
    intro x y edge returns
    exact mag.acyclic x y edge.1 (ancestor_mono (r := (circleSubdiagram base).directed)
      (fun {_ _} e => e.1) returns)
  have sourceAncestral (x y : V) (paired : Spouses (circleSubdiagram base) x y) :
      ¬ Ancestor (circleSubdiagram base).directed x y ∧ ¬ Ancestor (circleSubdiagram base).directed y x := by
    have source := mag.ancestral x y (paired.imp And.left And.left)
    exact ⟨fun r => source.1 (ancestor_mono (r := (circleSubdiagram base).directed) (fun {_ _} e => e.1) r),
      fun r => source.2 (ancestor_mono (r := (circleSubdiagram base).directed) (fun {_ _} e => e.1) r)⟩
  obtain ⟨orientation, orientationMAG, pure, circleSkeleton, retains, _⟩ :=
    collider_free_DAG_extension finite (circleSubdiagram base) sourceAcyclic sourceAncestral
      (circle_collider_free_of_balance mag balance)
  obtain ⟨acyclic, ancestral⟩ := head_saturated_is_acyclic_and_ancestral mag balance
    (fun _ _ e => orientationMAG.acyclic _ _ e) pure circleSkeleton retains
  exact head_saturated_maximal mag balance acyclic ancestral

theorem loyal_MAG_exists (mag : BaseMAG base) (finite : Enumerated V)
    (balance : InvariantHeadBalance base) : ∃ leg, LoyalEquivalent base leg :=
  LoyalCompletionBridge.loyal_MAG_exists mag finite balance (head_saturated_maximal_of_balance mag finite balance)

universe v w
variable {Full Root : Type} {Value : Full → Type v} {RootValue : Root → Type w}
variable {graph : Graph Full}

theorem induced_MAG_has_loyal_representative (original : RootSCM Value RootValue graph)
    (visible : Full → Prop) (vertices : Enumerated (Observed visible))
    (balance : InvariantHeadBalance (inducedMAG original visible)) :
    ∃ leg, LoyalEquivalent (inducedMAG original visible) leg ∧
      Nonempty (Representative original visible leg) :=
  LoyalCompletionBridge.induced_MAG_has_loyal_representative original visible vertices balance
    (head_saturated_maximal_of_balance (inducedMAG_is_MAG (visible := visible) original) vertices balance)

#print axioms head_saturated_maximal_of_balance
#print axioms loyal_MAG_exists
#print axioms induced_MAG_has_loyal_representative

end CtfLean.LoyalCompletionWithBalance
