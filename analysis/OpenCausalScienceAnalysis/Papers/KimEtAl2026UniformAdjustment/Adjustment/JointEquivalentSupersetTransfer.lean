import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointEquivalentSupersets
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointBackdoorAdapter

namespace NPAdjustment.JointEquivalentSupersetTransfer

open CtfLean.BowDownward CtfLean.MSeparation
open NPAdjustment.ConditionII (Union)
open NPAdjustment.HiddenTerminalCuts (Subset)
open NPAdjustment.SetEndpointAugmentation NPAdjustment.JointOutcomeBoundary
open NPAdjustment.JointAdjustmentCandidates NPAdjustment.JointEquivalentSupersets

variable {V : Type}

/-- The original-graph outcome independence for an equivalent superset,
with the propensity premise stated in the same original graph. -/
theorem equivalent_superset_outcome_separated_original {g : Diagram V} {sources selected : V → Prop}
    {target : V} (irrefl : ∀ v, ¬ g.directed v v) (different : ¬ sources target)
    (targetRoot : roots g sources target target) (adjusts : valid g sources target selected)
    (contains : Subset (runge g sources target) selected)
    (separatedExtra : ∀ v, selected v → ¬ runge g sources target v →
      separated g sources v (runge g sources target)) :
    ∀ v, selected v → ¬ runge g sources target v →
      MSeparated g (Union sources (runge g sources target)) target v := by
  have rungeValid := runge_valid irrefl different targetRoot adjusts
  have sepInBackdoor (v : V) (hv : selected v) (notRunge : ¬ runge g sources target v) :
      separated (properBackdoor g sources target) sources v (runge g sources target) :=
    (JointBackdoorAdapter.treatment_separated_iff (adjusts.1 hv)
      (fun _ hz => rungeValid.1 hz)).mp (separatedExtra v hv notRunge)
  intro v hv notRunge
  apply (JointBackdoorAdapter.outcome_separated_iff different
    (fun ha => source_outside_allowed ha (adjusts.1 hv)) (fun _ ha => .inl ha)).mpr
  exact equivalent_superset_outcome_separated irrefl different targetRoot adjusts
    contains sepInBackdoor v hv notRunge

end NPAdjustment.JointEquivalentSupersetTransfer

#print axioms NPAdjustment.JointEquivalentSupersetTransfer.equivalent_superset_outcome_separated_original
