import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGRanking
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGMarkEquivalence
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGResponseRepresentation

/-! The response-preserving representative follows from the two published
graphical premises, without supplying a mark sequence as an input. -/

namespace CtfLean.LEGInducedCover

open WorldTerms FiniteExogenous HiddenElimination ObservedProjection
open BowDownward LatentProjection MAGMarkExtension LEGMarkSelection LEGMarkSchedule LEGRanking
open InducedMAG LEGMarkEquivalence LEGResponseRepresentation

def LoyalMAGExistence (V : Type) : Prop :=
  ∀ base : Diagram V, BaseMAG base → ∃ leg, LoyalEquivalent base leg

universe v w
variable {Full Root : Type} {Value : Full → Type v} {RootValue : Root → Type w}
variable {graph : Graph Full}

theorem representative_for_loyal_mag (original : RootSCM Value RootValue graph)
    (visible : Full → Prop) (vertices : Enumerated (Observed visible))
    (criterion : CommonDiscriminatingPathCriterion (Observed visible))
    {leg : Diagram (Observed visible)}
    (loyal : LoyalEquivalent (inducedMAG original visible) leg) :
    Nonempty (Representative original visible leg) := by
  have baseMAG := inducedMAG_is_MAG (visible := visible) original
  obtain ⟨start, marks, moves⟩ := finite_sequence_to_subsuming_mag vertices
    (local_sufficiency_of_common_discriminating_paths criterion) loyal.mag baseMAG
    (MarkovEquivalent.symm loyal.equivalent) loyal.loyal
  have projects := transfer_projection_across_same_marks
    (projectsTo_maximal_projection (ordinaryProjection original visible)) marks.symm
  exact representative_along_projected_sequence original visible vertices projects moves

theorem induced_MAG_has_loyal_representative (original : RootSCM Value RootValue graph)
    (visible : Full → Prop) (vertices : Enumerated (Observed visible))
    (criterion : CommonDiscriminatingPathCriterion (Observed visible))
    (existsLoyal : LoyalMAGExistence (Observed visible)) :
    ∃ leg, LoyalEquivalent (inducedMAG original visible) leg ∧
      Nonempty (Representative original visible leg) := by
  obtain ⟨leg, witness⟩ := existsLoyal _ (inducedMAG_is_MAG (visible := visible) original)
  exact ⟨leg, witness, representative_for_loyal_mag original visible vertices criterion witness⟩

#print axioms representative_for_loyal_mag
#print axioms induced_MAG_has_loyal_representative

end CtfLean.LEGInducedCover
