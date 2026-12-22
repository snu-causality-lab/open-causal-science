import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointObservedAdjustment
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointEquivalentSupersetTransfer
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointConditionIObserved

namespace NPAdjustment.JointFullGraphCharacterization

open CtfLean.BowDownward CtfLean.MSeparation
open NPAdjustment.ConditionII (Union Difference)
open NPAdjustment.HiddenTerminalCuts (Subset)
open NPAdjustment.SetEndpointAugmentation NPAdjustment.JointOutcomeBoundary
open NPAdjustment.JointAdjustmentCandidates NPAdjustment.JointGraphMoves
open NPAdjustment.JointObservedAdjustment NPAdjustment.JointProjectionObservedSupport
open NPAdjustment.JointProjectionHiddenForbidden
open NPAdjustment.OrdinaryProjectionAdapter (dag projection ordinary_projection_connection_iff)

variable {V : Type}

def observedValid (edge : Rel V) (observed sources : V → Prop) (target : V)
    (selected : V → Prop) : Prop :=
  (∀ v, selected v → observed v) ∧ valid (dag edge) sources target selected

/-- The scope of the proper-path branch: a ranked DAG, observed treatments
and outcome, a proper causal path, and one observed valid adjustment set. -/
structure Setup (edge : Rel V) (observed sources : V → Prop) (target : V) where
  rank : V → Nat
  ranked : ∀ {x y}, edge x y → rank x < rank y
  sourcesObserved : ∀ a, sources a → observed a
  targetObserved : observed target
  targetRoot : roots (dag edge) sources target target
  baseline : V → Prop
  baselineValid : observedValid edge observed sources target baseline

namespace Setup

variable {edge : Rel V} {observed sources : V → Prop} {target : V}

abbrev projected (edge : Rel V) (observed : V → Prop) : Diagram V := projection edge observed
abbrev rungeSet (edge : Rel V) (observed sources : V → Prop) (target : V) : V → Prop :=
  runge (projected edge observed) sources target
abbrev ssrSet (edge : Rel V) (observed sources : V → Prop) (target : V) : V → Prop :=
  ssr (projected edge observed) sources target

theorem target_not_source (s : Setup edge observed sources target) : ¬ sources target :=
  root_outside_sources s.targetRoot

theorem projected_root (s : Setup edge observed sources target) :
    roots (projected edge observed) sources target target :=
  (JointProjectionRoutes.observed_causal_node_iff s.sourcesObserved s.targetObserved s.targetObserved).mpr s.targetRoot

theorem observed_valid_iff_projected (s : Setup edge observed sources target) {selected : V → Prop}
    (support : ∀ v, selected v → observed v) :
    observedValid edge observed sources target selected ↔ valid (projected edge observed) sources target selected := by
  have equivalence := adjustment_validity_projection_iff s.rank s.ranked s.target_not_source
    s.baselineValid.2 s.sourcesObserved s.targetObserved support
  exact ⟨fun original => equivalence.mp original.2, fun projected => ⟨support, equivalence.mpr projected⟩⟩

theorem runge_full_valid (s : Setup edge observed sources target) :
    observedValid edge observed sources target (rungeSet edge observed sources target) :=
  ⟨fun _ => runge_observed, (projected_candidates_full_valid s.rank s.ranked s.target_not_source
    s.targetRoot s.baselineValid.2 s.sourcesObserved s.targetObserved s.baselineValid.1).1⟩

theorem ssr_full_valid (s : Setup edge observed sources target) :
    observedValid edge observed sources target (ssrSet edge observed sources target) :=
  ⟨fun _ => ssr_observed, (projected_candidates_full_valid s.rank s.ranked s.target_not_source
    s.targetRoot s.baselineValid.2 s.sourcesObserved s.targetObserved s.baselineValid.1).2⟩

theorem outcome_no_treated_descendant (s : Setup edge observed sources target) {a : V}
    (ha : sources a) : ¬ Ancestor edge target a :=
  no_treated_descendant_of_root (fun v e => Nat.lt_irrefl (s.rank v) (s.ranked e))
    s.target_not_source s.baselineValid.2 s.targetRoot ha

theorem outcome_no_adjusted_descendant (s : Setup edge observed sources target)
    {selected : V → Prop} (hZ : observedValid edge observed sources target selected) {v : V}
    (hv : selected v) : ¬ Ancestor edge target v :=
  fun path => hZ.2.1 hv (.inr ⟨target, s.targetRoot, path⟩)

theorem no_source_in_adjustment {selected : V → Prop}
    (adjusts : observedValid edge observed sources target selected) (a : V) (ha : sources a) : ¬ selected a :=
  fun selectedA => source_outside_allowed ha (adjusts.2.1 selectedA)

theorem no_outcome_in_adjustment (s : Setup edge observed sources target) {selected : V → Prop}
    (adjusts : observedValid edge observed sources target selected) : ¬ selected target :=
  fun selectedY => root_outside_allowed s.targetRoot (adjusts.2.1 selectedY)

private theorem compared_treatment_separation_iff (s : Setup edge observed sources target)
    {selected : V → Prop} (hZ : observedValid edge observed sources target selected) {q : V}
    (seenQ : observed q) (qNotSource : ¬ sources q) :
    separated (projected edge observed) sources q selected ↔ separated (dag edge) sources q selected :=
  separated_projection_iff s.rank s.ranked s.sourcesObserved seenQ hZ.1 qNotSource
    (no_source_in_adjustment hZ)

private theorem compared_outcome_separation_iff (s : Setup edge observed sources target)
    {selected : V → Prop} (hZ : observedValid edge observed sources target selected) {q : V}
    (seenQ : observed q) (different : target ≠ q) :
    MSeparated (projected edge observed) (Union sources selected) target q ↔
      MSeparated (dag edge) (Union sources selected) target q := by
  have support (v : V) (hv : Union sources selected v) : observed v :=
    hv.elim (s.sourcesObserved v) (hZ.1 v)
  exact not_congr (ordinary_projection_connection_iff s.rank s.ranked s.targetObserved seenQ different
    support (fun hv => hv.elim s.target_not_source (s.no_outcome_in_adjustment hZ)))

/-- Every separation used in the three comparison moves is a separation in
the original DAG, and every set being compared is observed and valid there. -/
theorem sufficient_comparisons (s : Setup edge observed sources target) {selected : V → Prop}
    (hZ : observedValid edge observed sources target selected)
    (conditionI : JointConditionI.passes (projected edge observed) sources target)
    (conditionII : JointConditionI.passesII (projected edge observed) sources target) :
    let g := projected edge observed
    let h := properBackdoor g sources target
    let o := runge g sources target
    let B := shared h sources o selected
    apart (dag edge) sources (added h sources o selected) selected ∧
      observedValid edge observed sources target (enlarged h sources o selected) ∧
      observedValid edge observed sources target B ∧
      (∀ q, removed o selected q → MSeparated (dag edge) (Union sources B) target q) ∧
      apart (dag edge) sources (Difference o B) B := by
  let g := projected edge observed
  let h := properBackdoor g sources target
  let o := runge g sources target
  let B := shared h sources o selected
  have observedO := s.runge_full_valid
  have projectedZ := (s.observed_valid_iff_projected hZ.1).mp hZ
  obtain ⟨first, plusValid, sharedValid, middle, last⟩ := JointConditionI.joint_graphical_sufficiency
    (projected_irrefl s.rank s.ranked) s.target_not_source s.projected_root projectedZ conditionI conditionII
  have plusSupport (v : V) (included : enlarged h sources o selected v) : observed v :=
    included.elim (hZ.1 v) (fun h => observedO.1 v h.1)
  have sharedSupport (v : V) (hv : B v) : observed v := observedO.1 v hv.1
  have validPlus := (s.observed_valid_iff_projected plusSupport).mpr plusValid
  have validShared := (s.observed_valid_iff_projected sharedSupport).mpr sharedValid
  refine ⟨?_, validPlus, validShared, ?_, ?_⟩
  · intro d hd
    exact (s.compared_treatment_separation_iff hZ (observedO.1 d hd.1)
      (fun ha => no_source_in_adjustment observedO d ha hd.1)).mp (first d hd)
  · intro q hq
    have different : target ≠ q := fun eq => s.no_outcome_in_adjustment hZ (eq.symm ▸ hq.1)
    exact (s.compared_outcome_separation_iff validShared (hZ.1 q hq.1) different).mp (middle q hq)
  · intro d hd
    exact (s.compared_treatment_separation_iff validShared (observedO.1 d hd.1)
      (fun ha => no_source_in_adjustment observedO d ha hd.1)).mp (last d hd)

private theorem active_connection_of_not_apart (s : Setup edge observed sources target)
    {selected targets : V → Prop} (hZ : observedValid edge observed sources target selected)
    (seenTargets : ∀ v, targets v → observed v) (disjoint : ∀ v, targets v → ¬ sources v)
    (notApart : ¬ apart (projected edge observed) sources targets selected) :
    ∃ a, sources a ∧ ∃ d, targets d ∧ ActiveWalk (dag edge) selected a d := by
  apply Classical.byContradiction
  intro noConnection
  apply notApart
  intro d hd
  apply (s.compared_treatment_separation_iff hZ (seenTargets d hd) (disjoint d hd)).mpr
  intro a ha connected
  obtain ⟨i, o, inside, active, _⟩ := connected
  exact noConnection ⟨a, ha, d, hd, i, o, inside, active⟩

/-- A failure of Condition II gives an active full-DAG path from a treatment
to an added Runge vertex given SSR's set. The outcome is an ancestor of
neither a treatment nor an observed adjustment vertex used in the comparison. -/
theorem conditionII_failure_active_connection (s : Setup edge observed sources target)
    (failure : ¬ JointConditionI.passesII (projected edge observed) sources target) :
    let o := rungeSet edge observed sources target
    let b := ssrSet edge observed sources target
    (∃ a, sources a ∧ ∃ d, Difference o b d ∧ ActiveWalk (dag edge) b a d) ∧
      ∀ v, sources v ∨ o v ∨ b v → ¬ Ancestor edge target v := by
  let o := rungeSet edge observed sources target
  let b := ssrSet edge observed sources target
  have observedO := s.runge_full_valid
  have observedB := s.ssr_full_valid
  refine ⟨active_connection_of_not_apart s observedB (fun _ hd => observedO.1 _ hd.1)
    (fun d hd ha => no_source_in_adjustment observedO d ha hd.1) failure, ?_⟩
  rintro v (a | o | b)
  · exact s.outcome_no_treated_descendant a
  · exact s.outcome_no_adjusted_descendant observedO o
  · exact s.outcome_no_adjusted_descendant observedB b

/-- The strict-propensity witness for a candidate superset starts from an
active path in the full DAG given the Runge set. No treatment or adjustment
vertex used in the comparison descends from the outcome. -/
theorem superset_failure_active_connection (s : Setup edge observed sources target) {selected : V → Prop}
    (hZ : observedValid edge observed sources target selected)
    (failure : ¬ apart (projected edge observed) sources (removed (rungeSet edge observed sources target) selected)
      (rungeSet edge observed sources target)) :
    let o := rungeSet edge observed sources target
    (∃ a, sources a ∧ ∃ d, removed o selected d ∧ ActiveWalk (dag edge) o a d) ∧
      ∀ v, sources v ∨ o v ∨ selected v → ¬ Ancestor edge target v := by
  let o := rungeSet edge observed sources target
  have observedO := s.runge_full_valid
  refine ⟨active_connection_of_not_apart s observedO (fun _ hd => hZ.1 _ hd.1)
    (fun d hd ha => no_source_in_adjustment hZ d ha hd.1) failure, ?_⟩
  rintro v (a | o | selectedV)
  · exact s.outcome_no_treated_descendant a
  · exact s.outcome_no_adjusted_descendant observedO o
  · exact s.outcome_no_adjusted_descendant hZ selectedV

/-- The alternative to the strict-propensity witness gives the outcome
independence in the full DAG, so the variance model need not assert Markovity
for hidden coordinates regarded as isolated by the projection. -/
theorem superset_outcome_separated (s : Setup edge observed sources target) {selected : V → Prop}
    (hZ : observedValid edge observed sources target selected)
    (contains : Subset (rungeSet edge observed sources target) selected)
    (apartExtras : apart (dag edge) sources (removed (rungeSet edge observed sources target) selected)
      (rungeSet edge observed sources target)) :
    ∀ q, removed (rungeSet edge observed sources target) selected q →
      MSeparated (dag edge) (Union sources (rungeSet edge observed sources target)) target q := by
  let g := projected edge observed
  let o := runge g sources target
  have observedO := s.runge_full_valid
  have projectedZ := (s.observed_valid_iff_projected hZ.1).mp hZ
  have dyn := JointEquivalentSupersetTransfer.equivalent_superset_outcome_separated_original
    (projected_irrefl s.rank s.ranked) s.target_not_source s.projected_root projectedZ contains
    (fun v inclusion out => (s.compared_treatment_separation_iff observedO (hZ.1 v inclusion)
      (fun ha => no_source_in_adjustment hZ v ha inclusion)).mpr (apartExtras v ⟨inclusion, out⟩))
  intro q hq
  have different : target ≠ q := fun eq => s.no_outcome_in_adjustment hZ (eq.symm ▸ hq.1)
  exact (s.compared_outcome_separation_iff observedO (hZ.1 q hq.1) different).mp (dyn q hq.1 hq.2)

/-- Every failed Condition I has a collider-path witness whose adjustment
set is observed and valid in the full graph. -/
theorem conditionI_failure_observed_witness (s : Setup edge observed sources target)
    (failure : ¬ JointConditionI.passes (projected edge observed) sources target) :
    let p := projected edge observed
    ∃ (n w : V) (inside : List V) (selected : V → Prop),
      observedValid edge observed sources target selected ∧
      JointConditionI.excluded p sources target n ∧ roots p sources target w ∧
      ColliderPath (properBackdoor p sources target) (JointBoundaryPaths.rungeColliders p sources target)
        n true w true inside ∧ selected n ∧ ∀ v ∈ inside, selected v := by
  have witness : JointConditionIObserved.observedFailure edge observed sources target := by
    apply Classical.byContradiction
    intro none
    exact failure ((JointConditionIObserved.passes_iff_no_observed_failure edge observed sources target).mpr none)
  obtain ⟨n, w, inside, selected, support, excludedN, wRoot, path, projValid, nIncluded, interiorIncluded⟩ := witness
  exact ⟨n, w, inside, selected, (s.observed_valid_iff_projected support).mpr projValid,
    excludedN, wRoot, path, nIncluded, interiorIncluded⟩

/-- Omitting any candidate member yields a projected collider path with a
missing start and only retained candidate vertices in its interior. -/
theorem missing_candidate_projected_path (s : Setup edge observed sources target)
    {selected : V → Prop} (hZ : observedValid edge observed sources target selected)
    (omits : ¬ Subset (rungeSet edge observed sources target) selected) :
    let p := projected edge observed
    let o := runge p sources target
    ∃ r w first inside, o r ∧ ¬ selected r ∧ roots p sources target w ∧
      ColliderPath p (fun v => o v ∧ selected v) r first w true inside := by
  have missing : ∃ x, rungeSet edge observed sources target x ∧ ¬ selected x := by
    apply Classical.byContradiction
    intro none
    apply omits
    intro x hx
    exact Classical.byContradiction (fun hz => none ⟨x, hx, hz⟩)
  obtain ⟨x, hx, notSelected⟩ := missing
  exact JointBoundaryWitnessPaths.missing_runge_path (projected_irrefl s.rank s.ranked)
    s.target_not_source s.projected_root ((s.observed_valid_iff_projected hZ.1).mp hZ) hx notSelected

end Setup

end NPAdjustment.JointFullGraphCharacterization

#print axioms NPAdjustment.JointFullGraphCharacterization.Setup.sufficient_comparisons
#print axioms NPAdjustment.JointFullGraphCharacterization.Setup.conditionII_failure_active_connection
#print axioms NPAdjustment.JointFullGraphCharacterization.Setup.superset_failure_active_connection
#print axioms NPAdjustment.JointFullGraphCharacterization.Setup.superset_outcome_separated
#print axioms NPAdjustment.JointFullGraphCharacterization.Setup.conditionI_failure_observed_witness

#print axioms NPAdjustment.JointFullGraphCharacterization.Setup.missing_candidate_projected_path
