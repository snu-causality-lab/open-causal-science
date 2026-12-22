import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.ConditionIPath
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.ProjectionAdjustmentInterface
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.TerminalSemantics

/-! The reduced terminal search uses the original, observed Condition I witness. -/

namespace NPAdjustment.ProjectedConditionICuts

open CtfLean.BowDownward CtfLean.MSeparation
open NPAdjustment.ConditionII NPAdjustment.ConditionIPath NPAdjustment.TerminalSemantics
open NPAdjustment.HiddenTerminalCuts NPAdjustment.OrdinaryProjectionAdapter
open NPAdjustment.ProjectionAdjustmentInterface
open NPAdjustment.RestrictedBackdoorProjection (Backdoor)

variable {V : Type}

/-- Failure of Condition I in the ordinary latent projection of a full DAG.
The witnesses for projected adjustment are restricted to observed vertices. -/
def ObservedFailure (e : Rel V) (a y : V) (obs : V → Prop) : Prop :=
  let g := projection e obs
  ∃ n w inner z, ExcludedBoundary g a y n ∧ CausalRoot g a y w ∧
    ColliderPath g (RungeColliders g a y) w true n true inner ∧
    ((∀ v, z v → obs v) ∧ (∀ v, z v → Eligible g a y v) ∧
      MSeparated (backdoor g a (CausalRoot g a y)) z a y) ∧
    z n ∧ (∀ v ∈ inner, z v)

theorem observed_condition_i_failure_iff_reduced_search (e : Rel V) (a y : V) (obs : V → Prop)
    (rank : V → Nat) (ranked : ∀ {s t}, e s t → rank s < rank t)
    (ha : obs a) (hy : obs y) (different : a ≠ y) (causal : Ancestor e a y) :
    let g := projection e obs
    let p := terminalProblem e a y obs
    ObservedFailure e a y obs ↔
      ∃ side, p.reducedCut (p.relevant (ExcludedBoundary g a y) (RungeColliders g a y)) side ∧
        p.findsPath side (Adjacent g) (ExcludedBoundary g a y) (RungeColliders g a y)
          (CausalRoot g a y) := by
  let g := projection e obs
  let h := Backdoor e a y
  let full := DagAdjustmentCompletion.Valid h a y (Allowed e a y obs)
  let projected := fun z : V → Prop => (∀ v, z v → obs v) ∧
    (∀ v, z v → Eligible g a y v) ∧ MSeparated (backdoor g a (CausalRoot g a y)) z a y
  have same : projected = full := by
    funext z
    apply propext
    constructor
    · rintro ⟨support, valid⟩
      exact (full_valid_iff_projected rank ranked ha hy different support).mpr valid
    · intro valid
      have support : ∀ v, z v → obs v := fun _ member => (valid.1 member).1
      exact ⟨support, (full_valid_iff_projected rank ranked ha hy different support).mp valid⟩
  have paths := condition_i_path_iff g a y projected
  rw [same] at paths
  have matched := paths.trans (reduced_condition_i_search e a y obs (fun x edge => Nat.lt_irrefl (rank x) (ranked edge))
    different causal (Adjacent g) (ExcludedBoundary g a y) (RungeColliders g a y) (CausalRoot g a y))
  rw [← same] at matched
  exact matched

end NPAdjustment.ProjectedConditionICuts

#print axioms NPAdjustment.ProjectedConditionICuts.observed_condition_i_failure_iff_reduced_search
