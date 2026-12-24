import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RecordedBalanceSupport
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RecordedBalanceR4Target

namespace CtfLean.RecordedHeadBalance

open BowDownward LatentProjection FiniteExogenous
open LEGMarkSelection OrientationRuleRun OrientationRuleSaturation
open RecordedCircleCompletion RecordedBalanceSupport RecordedBalanceR4Target

variable {V : Type} {base : Diagram V} {marks : Marks V}

/-- Zhang's first balance implication for the actual exhausted marks. -/
theorem saturated_recorded_head_balance (mag : BaseMAG base) (finite : Enumerated V)
    (run : OrientationRun base marks) (saturated : Saturated base marks) :
    RecordedHeadBalance base marks :=
  recorded_head_balance_of_R4_minimal_target_case mag finite run saturated
    (fun _ _ _ _ _ _ failure rule intoCenter intoTarget earlier =>
      R4_target_balance_failure_has_earlier_center mag run saturated failure rule intoCenter intoTarget earlier)

#print axioms saturated_recorded_head_balance

end CtfLean.RecordedHeadBalance
