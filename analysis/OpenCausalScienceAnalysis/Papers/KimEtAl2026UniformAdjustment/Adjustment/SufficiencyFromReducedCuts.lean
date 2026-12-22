import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.ConditionIObservedSupport
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.SufficiencyFullDAG

/-! # Sufficiency of the reduced terminal test and the full-DAG separation -/

namespace NPAdjustment.FullDAGSufficiency

open CtfLean.BowDownward CtfLean.MSeparation
open NPAdjustment.ConditionII NPAdjustment.ConditionIPath
open NPAdjustment.ProjectedConditionICuts NPAdjustment.TerminalSemantics
open NPAdjustment.OrdinaryProjectionAdapter NPAdjustment.ProjectionAdjustmentInterface
open NPAdjustment.RestrictedBackdoorProjection (Backdoor)

variable {V : Type} {e : Rel V} {obs : V → Prop} {a y : V}

theorem full_dag_sufficiency_from_tests
    (rank : V → Nat) (ranked : ∀ {x t}, e x t → rank x < rank t)
    {bound : Nat} (bounded : ∀ v, rank v ≤ bound)
    (ha : obs a) (hy : obs y) (different : a ≠ y) (causal : Ancestor e a y)
    (rungeValid : DagAdjustmentCompletion.Valid (Backdoor e a y) a y
      (fullAllowed e obs a y) (Runge (projection e obs) a y))
    (noCut :
      let g := projection e obs
      let p := terminalProblem e a y obs
      ¬ ∃ side, p.reducedCut (p.relevant (ExcludedBoundary g a y) (RungeColliders g a y)) side ∧
        p.findsPath side (Adjacent g) (ExcludedBoundary g a y) (RungeColliders g a y)
          (CausalRoot g a y))
    (separated : let g := projection e obs
      SetSeparated (dag e) a (Difference (Runge g a y) (SSR g a y)) (SSR g a y))
    {z : V → Prop} (zValid : DagAdjustmentCompletion.Valid (Backdoor e a y) a y
      (fullAllowed e obs a y) z) :
    let g := projection e obs
    SetSeparated (dag e) a (Added g a y z) z ∧
    DagAdjustmentCompletion.Valid (Backdoor e a y) a y (fullAllowed e obs a y) (Enlarged g a y z) ∧
    SetSeparated (dag e) y (Removed g a y z) (GivenTreatment a (Shared g a y z)) ∧
    DagAdjustmentCompletion.Valid (Backdoor e a y) a y (fullAllowed e obs a y) (Shared g a y z) ∧
    SetSeparated (dag e) a (Difference (Runge g a y) (Shared g a y z)) (Shared g a y z) := by
  let g := projection e obs
  have conditionI : ConditionI g a y := by
    apply Classical.byContradiction
    intro fails
    have observed := observed_failure_iff_not_condition_i.mpr fails
    exact noCut ((observed_condition_i_failure_iff_reduced_search e a y obs rank ranked ha hy
      different causal).mp observed)
  have conditionII := (condition_ii_iff_full_dag_separation rank ranked bounded ha hy different
    rungeValid).mpr separated
  exact full_dag_graph_sufficiency_comparisons rank ranked bounded ha hy different causal rungeValid
    conditionI conditionII zValid

#print axioms full_dag_sufficiency_from_tests

end NPAdjustment.FullDAGSufficiency
