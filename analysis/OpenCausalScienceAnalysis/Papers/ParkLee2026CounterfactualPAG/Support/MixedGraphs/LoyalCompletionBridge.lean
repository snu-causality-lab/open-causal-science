import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LoyalHeadSaturatedPaths
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.VerifiedLEGInducedCover

/-! An explicit loyal equivalent graph and response-preserving cover
assuming the head-propagation and maximality facts for the invariant marks. -/

namespace CtfLean.LoyalCompletionBridge

open BowDownward LatentProjection MaximalProjectionCompletion
open LEGMarkEquivalence LoyalMAGCompletion InvariantMarkBalance
open LoyalMarkEquivalence LoyalCompletionAncestry LoyalHeadSaturatedPaths
open WorldTerms FiniteExogenous HiddenElimination ObservedProjection
open InducedMAG LEGMarkSchedule LEGResponseRepresentation LEGInducedCover

variable {V : Type} {base : Diagram V}

/-- The invariant-head tail augmentation creates no inducing adjacency
between vertices that are nonadjacent in the original MAG. -/
def HeadSaturatedMaximal (base : Diagram V) : Prop :=
  ∀ s t, projectedAdj (headSaturated base) s t → GraphAdj base s t

theorem loyal_completion_is_MAG (mag : BaseMAG base) (balance : InvariantHeadBalance base)
    (headMaximality : HeadSaturatedMaximal base) : LoyalCircleCompletionIsMAG base := by
  intro circle circleMAG pure skeleton _ retains
  obtain ⟨acyclic, ancestral⟩ := loyal_completion_is_acyclic_and_ancestral mag balance
    (fun _ _ edge => circleMAG.acyclic _ _ edge) pure skeleton retains
  have keepsSkeleton := completed_marks_keep_skeleton pure skeleton
  refine ⟨fun _ _ edge => acyclic edge, ancestral, ?_⟩
  intro s t inducing
  apply (keepsSkeleton s t).mp
  apply Classical.byContradiction
  intro absent
  exact absent (headMaximality s t (loyal_completion_inducing_reduces_to_head_saturated
    mag balance acyclic ancestral keepsSkeleton absent inducing))

theorem loyal_MAG_exists (mag : BaseMAG base) (finite : Enumerated V)
    (balance : InvariantHeadBalance base) (headMaximality : HeadSaturatedMaximal base) :
    ∃ leg, LoyalEquivalent base leg :=
  loyal_MAG_exists_of_balance_and_graph_validity mag finite balance
    (loyal_completion_is_MAG mag balance headMaximality)

universe v w
variable {Full Root : Type} {Value : Full → Type v} {RootValue : Root → Type w}
variable {graph : Graph Full}

theorem induced_MAG_has_loyal_representative (original : RootSCM Value RootValue graph)
    (visible : Full → Prop) (vertices : Enumerated (Observed visible))
    (balance : InvariantHeadBalance (inducedMAG original visible))
    (headMaximality : HeadSaturatedMaximal (inducedMAG original visible)) :
    ∃ leg, LoyalEquivalent (inducedMAG original visible) leg ∧
      Nonempty (Representative original visible leg) := by
  obtain ⟨leg, loyal⟩ := loyal_MAG_exists (inducedMAG_is_MAG (visible := visible) original)
    vertices balance headMaximality
  exact ⟨leg, loyal, VerifiedLEGInducedCover.representative_for_loyal_mag original visible vertices loyal⟩

#print axioms loyal_completion_is_MAG
#print axioms loyal_MAG_exists
#print axioms induced_MAG_has_loyal_representative

end CtfLean.LoyalCompletionBridge
