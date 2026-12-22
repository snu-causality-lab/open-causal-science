import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.SufficiencyFromReducedCuts

/-! # Runge's Theorem 1 in the full-DAG sufficiency statement

`full_dag_sufficiency_from_tests` takes `rungeValid`, the validity of Runge's set in the
full DAG (Runge 2021, Theorem 1), as a hypothesis.  Validity has two conjuncts: the set
avoids the forbidden vertices, and it blocks every proper back-door path.

* The first conjunct follows from the paper's own `ConditionII.runge_is_eligible`.  Its
  public counterpart, `OpenCausalScience.Papers.Runge2021.OSetForbidden.o_set_avoids_forbidden`
  (OpenCausalScience `2418741`), proves it for Runge's Definition 3 stated on `MixedGraph n`
  with a separation test given the valid ancestors; the paper's eligibility is stated on the
  latent projection with a safe-vertex condition, so no conversion is needed for this
  conjunct.
* The second conjunct has no public proof at `2418741`: the module docstring of
  `Runge2021.OSetForbidden` lists noncausal-path blocking as an additional obligation, and
  `Runge2021.OSet`, `Runge2021.AdjustmentInformation`, `Runge2021.ConditionIExample`,
  `HenckelEtAl2022.DAGOSet`, `WitteEtAl2020.ForbiddenProjection` and
  `PerkovicEtAl2018.DAGAdjustment` contain no validity theorem for the O-set.

The corollary below therefore keeps only the blocking conjunct, stated in the projected
proper back-door diagram that Conditions I and II use. -/

namespace NPAdjustment.FullDAGSufficiency

open CtfLean.BowDownward CtfLean.MSeparation
open NPAdjustment.ConditionII NPAdjustment.ConditionIPath
open NPAdjustment.ProjectedConditionICuts NPAdjustment.TerminalSemantics
open NPAdjustment.OrdinaryProjectionAdapter NPAdjustment.ProjectionAdjustmentInterface
open NPAdjustment.RestrictedBackdoorProjection (Backdoor)

variable {V : Type} {e : Rel V} {obs : V → Prop} {a y : V}

/-- Runge's set is valid in the full DAG as soon as it blocks the proper back-door paths
of the latent projection: the forbidden-set conjunct of Runge's Theorem 1 is proved. -/
theorem runge_valid_of_blocking
    (rank : V → Nat) (ranked : ∀ {x t}, e x t → rank x < rank t)
    (ha : obs a) (hy : obs y) (different : a ≠ y)
    (blocking : MSeparated (backdoor (projection e obs) a (CausalRoot (projection e obs) a y))
      (Runge (projection e obs) a y) a y) :
    DagAdjustmentCompletion.Valid (Backdoor e a y) a y (fullAllowed e obs a y)
      (Runge (projection e obs) a y) :=
  (full_valid_iff_projected rank ranked ha hy different runge_projected_support).mpr
    ⟨fun _ h => runge_is_eligible (projection_ranking rank ranked) h, blocking⟩

/-- `full_dag_sufficiency_from_tests` with Runge's Theorem 1 reduced to its blocking
conjunct. -/
theorem full_dag_sufficiency_from_tests_of_blocking
    (rank : V → Nat) (ranked : ∀ {x t}, e x t → rank x < rank t)
    {bound : Nat} (bounded : ∀ v, rank v ≤ bound)
    (ha : obs a) (hy : obs y) (different : a ≠ y) (causal : Ancestor e a y)
    (blocking : MSeparated (backdoor (projection e obs) a (CausalRoot (projection e obs) a y))
      (Runge (projection e obs) a y) a y)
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
    SetSeparated (dag e) a (Difference (Runge g a y) (Shared g a y z)) (Shared g a y z) :=
  full_dag_sufficiency_from_tests rank ranked bounded ha hy different causal
    (runge_valid_of_blocking rank ranked ha hy different blocking) noCut separated zValid

end NPAdjustment.FullDAGSufficiency
