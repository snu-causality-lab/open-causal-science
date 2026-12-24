import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SaturatedArrowheadCompleteness

namespace CtfLean.VerifiedLoyalMAGExistence

open BowDownward LatentProjection LEGMarkSelection LEGMarkSchedule FiniteExogenous
open OrientationRuleSaturation SaturatedArrowheadCompleteness

variable {V : Type} {base : Diagram V}

theorem finite_MAG_has_loyal_equivalent (mag : BaseMAG base) (finite : Enumerated V) :
    ∃ leg, LoyalEquivalent base leg :=
  P1FromOrientationSupport.loyal_MAG_exists_of_orientation_support mag finite
    (exhausted_arrowhead_completeness_supplies_orientation_support mag finite
      (finite_MAG_exhausted_arrowhead_complete mag finite))

open WorldTerms HiddenElimination ObservedProjection InducedMAG LEGResponseRepresentation

universe v w
variable {Full Root : Type} {Value : Full → Type v} {RootValue : Root → Type w}
variable {graph : Graph Full}

theorem induced_MAG_has_finite_loyal_representative (original : RootSCM Value RootValue graph)
    (visible : Full → Prop) (vertices : Enumerated (Observed visible)) :
    ∃ leg, LoyalEquivalent (inducedMAG original visible) leg ∧
      Nonempty (Representative original visible leg) :=
  OrientationRuleSaturation.induced_MAG_has_loyal_representative original visible vertices
    (finite_MAG_exhausted_arrowhead_complete
      (inducedMAG_is_MAG (visible := visible) original) vertices)

#print axioms finite_MAG_has_loyal_equivalent
#print axioms induced_MAG_has_finite_loyal_representative

end CtfLean.VerifiedLoyalMAGExistence
