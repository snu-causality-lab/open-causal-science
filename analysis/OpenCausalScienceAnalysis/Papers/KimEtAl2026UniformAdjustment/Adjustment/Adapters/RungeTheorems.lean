import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.RungeTheoremOne
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.EquivalentSupersetsGraph
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.ConditionIIProof
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.SufficiencyComparison
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.Adapters.RungeValidity

/-!
# Corollaries without Runge's Theorem 1 and Lemma B.7 as hypotheses

`RungeTheoremOne` proves the blocking conjunct of Runge (2021), Theorem 1
(`runge_blocks_of_valid`) and Lemma B.7 (`runge_descendant_connected`).  Each theorem of the
port that took them as hypotheses is restated here with the hypothesis replaced by the
existence of a valid adjustment set (or removed, when the statement already has one).  The
original theorems are unchanged.

`RungeWitness` checks on the DAG `false → true` that the premises of `runge_blocks_of_valid`
are satisfiable, and hence so is the `blocking` hypothesis of the phase-1 adapter
`runge_valid_of_blocking`.
-/

namespace NPAdjustment.ConditionII

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open NPAdjustment.HiddenTerminalCuts

variable {V : Type} {g : Diagram V} {a y : V}

/-- Lemma 12 (`lem:equivalent-supersets`), outcome separation, with Runge's Lemma B.7 proved. -/
theorem equivalent_supersets_outcome_separation_of_valid {rank : V → Nat}
    (ordering : Ranking g rank) (different : a ≠ y) (causal : Ancestor g.directed a y)
    {z : V → Prop} (allowed : ∀ v, z v → Eligible g a y v)
    (valid : MSeparated (backdoor g a (CausalRoot g a y)) z a y)
    (contains : Subset (Runge g a y) z)
    (treatment : SetSeparated g a (Difference z (Runge g a y)) (Runge g a y)) :
    SetSeparated g y (Difference z (Runge g a y)) (GivenTreatment a (Runge g a y)) :=
  equivalent_supersets_outcome_separation ordering different causal
    (fun _ _ excluded route => runge_descendant_connected ordering different causal excluded route)
    allowed valid contains treatment

/-- Lemma 15 (`lem:ii`) with Runge's Theorem 1 proved from any valid set. -/
theorem verified_condition_ii_iff_single_separation_of_valid {rank : V → Nat}
    (ordering : Ranking g rank) {bound : Nat} (bounded : ∀ x, rank x ≤ bound)
    (different : a ≠ y) (causal : Ancestor g.directed a y)
    {z : V → Prop} (zAllowed : ∀ v, z v → Eligible g a y v)
    (zValid : MSeparated (backdoor g a (CausalRoot g a y)) z a y) :
    OriginalII g a y (Runge g a y) (RungeColliders g a y) ↔
      SetSeparated g a (Difference (Runge g a y) (SSR g a y)) (SSR g a y) :=
  verified_condition_ii_iff_single_separation ordering bounded different
    (runge_blocks_of_valid ordering different causal zAllowed zValid)

theorem verified_core_separation_of_valid {rank : V → Nat} (ordering : Ranking g rank)
    {bound : Nat} (bounded : ∀ x, rank x ≤ bound) (different : a ≠ y)
    (causal : Ancestor g.directed a y)
    (original : OriginalII g a y (Runge g a y) (RungeColliders g a y))
    {z : V → Prop} (zAllowed : ∀ v, z v → Eligible g a y v)
    (zValid : MSeparated (backdoor g a (CausalRoot g a y)) z a y) :
    SetSeparated g a (Difference (Core g a y (Runge g a y)) z) z :=
  verified_core_separation ordering bounded different
    (runge_blocks_of_valid ordering different causal zAllowed zValid) original zAllowed zValid

/-- Theorem 4, sufficiency, on the observed graph, with Runge's Theorem 1 proved. -/
theorem graph_sufficiency_comparisons_of_valid {rank : V → Nat} (ordering : Ranking g rank)
    {bound : Nat} (bounded : ∀ v, rank v ≤ bound) (different : a ≠ y)
    (causal : Ancestor g.directed a y) (conditionI : ConditionI g a y)
    (conditionII : OriginalII g a y (Runge g a y) (RungeColliders g a y))
    {z : V → Prop} (zAllowed : ∀ v, z v → Eligible g a y v)
    (zValid : MSeparated (backdoor g a (CausalRoot g a y)) z a y) :
    SetSeparated g a (Added g a y z) z ∧
    MSeparated (backdoor g a (CausalRoot g a y)) (Enlarged g a y z) a y ∧
    SetSeparated g y (Removed g a y z) (GivenTreatment a (Shared g a y z)) ∧
    MSeparated (backdoor g a (CausalRoot g a y)) (Shared g a y z) a y ∧
    SetSeparated g a (Difference (Runge g a y) (Shared g a y z)) (Shared g a y z) :=
  graph_sufficiency_comparisons ordering bounded different causal conditionI
    (runge_blocks_of_valid ordering different causal zAllowed zValid) conditionII zAllowed zValid

#print axioms equivalent_supersets_outcome_separation_of_valid
#print axioms verified_condition_ii_iff_single_separation_of_valid
#print axioms graph_sufficiency_comparisons_of_valid

end NPAdjustment.ConditionII

namespace NPAdjustment.FullDAGSufficiency

open CtfLean.BowDownward CtfLean.MSeparation
open NPAdjustment.ConditionII NPAdjustment.ConditionIPath
open NPAdjustment.ProjectedConditionICuts NPAdjustment.TerminalSemantics
open NPAdjustment.OrdinaryProjectionAdapter NPAdjustment.ProjectionAdjustmentInterface
open NPAdjustment.RestrictedBackdoorProjection (Backdoor)

variable {V : Type} {e : Rel V} {obs : V → Prop} {a y : V}

/-- Runge's Theorem 1, blocking conjunct, for the latent projection of a full DAG: a valid
set in the full DAG makes Runge's set block the projected proper back-door paths. -/
theorem projected_runge_blocks_of_full_valid
    (rank : V → Nat) (ranked : ∀ {x t}, e x t → rank x < rank t)
    (ha : obs a) (hy : obs y) (different : a ≠ y) (causal : Ancestor e a y)
    {z : V → Prop} (zValid : DagAdjustmentCompletion.Valid (Backdoor e a y) a y
      (fullAllowed e obs a y) z) :
    MSeparated (backdoor (projection e obs) a (CausalRoot (projection e obs) a y))
      (Runge (projection e obs) a y) a y := by
  have zSupport : ∀ v, z v → obs v := fun _ h => (zValid.1 h).1
  have zp := (full_valid_iff_projected rank ranked ha hy different zSupport).mp zValid
  exact runge_blocks_of_valid (projection_ranking rank ranked) different
    ((observed_ancestry_iff ha hy).mpr causal) zp.1 zp.2

/-- **Runge (2021), Theorem 1**, for the latent projection of a full DAG: Runge's set is valid
in the full DAG whenever some set is. -/
theorem runge_valid_of_full_valid
    (rank : V → Nat) (ranked : ∀ {x t}, e x t → rank x < rank t)
    (ha : obs a) (hy : obs y) (different : a ≠ y) (causal : Ancestor e a y)
    {z : V → Prop} (zValid : DagAdjustmentCompletion.Valid (Backdoor e a y) a y
      (fullAllowed e obs a y) z) :
    DagAdjustmentCompletion.Valid (Backdoor e a y) a y (fullAllowed e obs a y)
      (Runge (projection e obs) a y) :=
  runge_valid_of_blocking rank ranked ha hy different
    (projected_runge_blocks_of_full_valid rank ranked ha hy different causal zValid)

theorem condition_ii_iff_full_dag_separation_of_valid
    (rank : V → Nat) (ranked : ∀ {x t}, e x t → rank x < rank t)
    {bound : Nat} (bounded : ∀ v, rank v ≤ bound)
    (ha : obs a) (hy : obs y) (different : a ≠ y) (causal : Ancestor e a y)
    {z : V → Prop} (zValid : DagAdjustmentCompletion.Valid (Backdoor e a y) a y
      (fullAllowed e obs a y) z) :
    let g := projection e obs
    OriginalII g a y (Runge g a y) (RungeColliders g a y) ↔
      SetSeparated (dag e) a (Difference (Runge g a y) (SSR g a y)) (SSR g a y) :=
  condition_ii_iff_full_dag_separation rank ranked bounded ha hy different
    (runge_valid_of_full_valid rank ranked ha hy different causal zValid)

theorem full_dag_graph_sufficiency_comparisons_of_valid
    (rank : V → Nat) (ranked : ∀ {x t}, e x t → rank x < rank t)
    {bound : Nat} (bounded : ∀ v, rank v ≤ bound)
    (ha : obs a) (hy : obs y) (different : a ≠ y) (causal : Ancestor e a y)
    (conditionI : ConditionI (projection e obs) a y)
    (conditionII : OriginalII (projection e obs) a y (Runge (projection e obs) a y)
      (RungeColliders (projection e obs) a y))
    {z : V → Prop} (zValid : DagAdjustmentCompletion.Valid (Backdoor e a y) a y
      (fullAllowed e obs a y) z) :
    let g := projection e obs
    SetSeparated (dag e) a (Added g a y z) z ∧
    DagAdjustmentCompletion.Valid (Backdoor e a y) a y (fullAllowed e obs a y) (Enlarged g a y z) ∧
    SetSeparated (dag e) y (Removed g a y z) (GivenTreatment a (Shared g a y z)) ∧
    DagAdjustmentCompletion.Valid (Backdoor e a y) a y (fullAllowed e obs a y) (Shared g a y z) ∧
    SetSeparated (dag e) a (Difference (Runge g a y) (Shared g a y z)) (Shared g a y z) :=
  full_dag_graph_sufficiency_comparisons rank ranked bounded ha hy different causal
    (runge_valid_of_full_valid rank ranked ha hy different causal zValid) conditionI conditionII
    zValid

/-- Theorem 4, sufficiency, in the full DAG from the two tests, with Runge's Theorem 1 proved:
no hypothesis on Runge's set remains. -/
theorem full_dag_sufficiency_from_tests_of_valid
    (rank : V → Nat) (ranked : ∀ {x t}, e x t → rank x < rank t)
    {bound : Nat} (bounded : ∀ v, rank v ≤ bound)
    (ha : obs a) (hy : obs y) (different : a ≠ y) (causal : Ancestor e a y)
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
    (runge_valid_of_full_valid rank ranked ha hy different causal zValid) noCut separated zValid

#print axioms runge_valid_of_full_valid
#print axioms full_dag_sufficiency_from_tests_of_valid

end NPAdjustment.FullDAGSufficiency

/-! ## Satisfiability of the premises -/

namespace NPAdjustment.RungeWitness

open CtfLean.BowDownward CtfLean.MSeparation NPAdjustment.ConditionII
open NPAdjustment.OrdinaryProjectionAdapter NPAdjustment.RestrictedBackdoorProjection

/-- The DAG `false → true` on `Bool`, every vertex observed. -/
def edge : Rel Bool := fun x z => x = false ∧ z = true

def observed : Bool → Prop := fun _ => True

def rank : Bool → Nat := fun b => if b then 1 else 0

theorem ranked {x z : Bool} (h : edge x z) : rank x < rank z := by
  obtain ⟨rfl, rfl⟩ := h
  decide

theorem tail_eq {w z : Bool} (h : HiddenTail edge observed w z) : w = z := by
  cases h with
  | here => rfl
  | prepend hidden _ _ => exact (hidden trivial).elim

theorem projected_edge : (projection edge observed).directed false true :=
  ⟨trivial, trivial, true, ⟨rfl, rfl⟩, .here true⟩

theorem root_true : CausalRoot (projection edge observed) false true true :=
  ⟨by decide, .tail (.refl false) projected_edge, .refl true⟩

/-- The proper back-door graph of `false → true` has no edges. -/
theorem no_edge {x u : Bool} {m i : Bool} :
    ¬ markedEdge (backdoor (projection edge observed) false
      (CausalRoot (projection edge observed) false true)) x m u i := by
  have directedFalse : ∀ s t, ¬ (backdoor (projection edge observed) false
      (CausalRoot (projection edge observed) false true)).directed s t := by
    rintro s t ⟨⟨_, _, w, ⟨rfl, rfl⟩, tail⟩, keep⟩
    have same := tail_eq tail
    subst same
    rcases keep with h | h
    · exact h rfl
    · exact h root_true
  have bidirectedFalse : ∀ s t, ¬ (backdoor (projection edge observed) false
      (CausalRoot (projection edge observed) false true)).bidirected s t := by
    rintro s t ⟨_, _, _, _, hidden, _, _⟩
    exact hidden trivial
  rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h | h⟩)
  · exact directedFalse _ _ h
  · exact directedFalse _ _ h
  · exact bidirectedFalse _ _ h
  · exact bidirectedFalse _ _ h

/-- The empty set is a valid adjustment set of `false → true`. -/
theorem empty_valid : MSeparated (backdoor (projection edge observed) false
    (CausalRoot (projection edge observed) false true)) (fun _ => False) false true := by
  rintro ⟨_, _, _, walk, _⟩
  cases walk with
  | edge mark => exact no_edge mark
  | prepend mark _ _ => exact no_edge mark

/-- All premises of `runge_blocks_of_valid` hold for `false → true`, and so does the
`blocking` hypothesis of the phase-1 adapter `runge_valid_of_blocking`. -/
theorem premises_satisfiable :
    Ranking (projection edge observed) rank ∧ (false ≠ true) ∧
      Ancestor (projection edge observed).directed false true ∧
      (∀ v, (fun _ : Bool => False) v → Eligible (projection edge observed) false true v) ∧
      MSeparated (backdoor (projection edge observed) false
        (CausalRoot (projection edge observed) false true)) (fun _ => False) false true ∧
      MSeparated (backdoor (projection edge observed) false
        (CausalRoot (projection edge observed) false true))
        (Runge (projection edge observed) false true) false true := by
  have order : Ranking (projection edge observed) rank :=
    NPAdjustment.ProjectionAdjustmentInterface.projection_ranking rank ranked
  have causal : Ancestor (projection edge observed).directed false true :=
    .tail (.refl false) projected_edge
  exact ⟨order, by decide, causal, fun _ h => h.elim, empty_valid,
    runge_blocks_of_valid (z := fun _ => False) order (by decide) causal (fun _ h => h.elim)
      empty_valid⟩

#print axioms premises_satisfiable

end NPAdjustment.RungeWitness
