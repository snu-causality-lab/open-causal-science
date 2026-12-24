import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGInducedCover
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ClosestPathActivation

/-! The response-preserving LEG cover, with the complete local
mark-preservation argument discharged in Lean. -/

namespace CtfLean.VerifiedLEGInducedCover

open WorldTerms FiniteExogenous HiddenElimination ObservedProjection
open BowDownward InducedMAG LEGMarkSchedule LEGResponseRepresentation LEGInducedCover
open ClosestPathActivation

universe v w

variable {Full Root : Type} {Value : Full → Type v} {RootValue : Root → Type w}
variable {graph : Graph Full}

theorem representative_for_loyal_mag (original : RootSCM Value RootValue graph)
    (visible : Full → Prop) (vertices : Enumerated (Observed visible))
    {leg : Diagram (Observed visible)}
    (loyal : LoyalEquivalent (inducedMAG original visible) leg) :
    Nonempty (Representative original visible leg) :=
  LEGInducedCover.representative_for_loyal_mag original visible vertices
    common_discriminating_paths_sufficient loyal

theorem induced_MAG_has_loyal_representative (original : RootSCM Value RootValue graph)
    (visible : Full → Prop) (vertices : Enumerated (Observed visible))
    (existsLoyal : LoyalMAGExistence (Observed visible)) :
    ∃ leg, LoyalEquivalent (inducedMAG original visible) leg ∧
      Nonempty (Representative original visible leg) :=
  LEGInducedCover.induced_MAG_has_loyal_representative original visible vertices
    common_discriminating_paths_sufficient existsLoyal

#print axioms representative_for_loyal_mag
#print axioms induced_MAG_has_loyal_representative

end CtfLean.VerifiedLEGInducedCover
