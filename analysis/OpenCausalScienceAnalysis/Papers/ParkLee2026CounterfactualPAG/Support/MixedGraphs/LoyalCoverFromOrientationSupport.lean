import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.P1FromOrientationSupport

/-! The manuscript's loyal cover using a single orientation-support premise. -/

namespace CtfLean.LoyalCoverFromOrientationSupport

open BowDownward LatentProjection FiniteExogenous WorldTerms HiddenElimination ObservedProjection
open InducedMAG LEGMarkSchedule LEGResponseRepresentation
open P1FromOrientationSupport

universe v w

variable {Full Root : Type} {Value : Full → Type v} {RootValue : Root → Type w}
variable {graph : Graph Full}

theorem induced_MAG_has_loyal_representative (original : RootSCM Value RootValue graph)
    (visible : Full → Prop) (vertices : Enumerated (Observed visible))
    (supports : OrientationRulesSupportAllInvariantHeads (inducedMAG original visible)) :
    ∃ leg, LoyalEquivalent (inducedMAG original visible) leg ∧
      Nonempty (Representative original visible leg) :=
  LoyalCompletionWithBalance.induced_MAG_has_loyal_representative original visible vertices
    (invariant_head_balance_of_orientation_support (inducedMAG_is_MAG (visible := visible) original) vertices supports)

#print axioms induced_MAG_has_loyal_representative

end CtfLean.LoyalCoverFromOrientationSupport
