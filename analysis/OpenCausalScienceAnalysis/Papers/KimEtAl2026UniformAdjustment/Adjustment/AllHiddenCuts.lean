import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.Adapters.RungeTheorems
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.UniformOptima

/-!
# The all-hidden-cut test for Condition I

Proposition 7 and Algorithm 1 of Overleaf revision `ad1f8c6` use all hidden
cuts. The filter for each cut uses only the labeled edges of relevant vertices.
The previous reduced-search theorem is independent of this version.
-/

namespace NPAdjustment.HiddenTerminalCuts.TerminalProblem

variable {T O : Type} (p : TerminalProblem T O)

/-- The vertices actually tested in one iteration of Algorithm 1. -/
def cutCandidates (spouses colliders : Vertices O) (side : T → Bool) : Vertices O :=
  fun q => p.relevant spouses colliders q ∧ ConstantOn (p.vertexEdges q) side

theorem cutCandidates_iff_available (spouses colliders : Vertices O) (side : T → Bool) (q : O) :
    p.cutCandidates spouses colliders side q ↔ p.available side q ∧ (spouses q ∨ colliders q) := by
  constructor
  · rintro ⟨⟨allowed, relevant⟩, sameSide⟩
    exact ⟨⟨allowed, sameSide⟩, relevant⟩
  · rintro ⟨⟨allowed, sameSide⟩, relevant⟩
    exact ⟨⟨allowed, relevant⟩, sameSide⟩

/-- The all-cut loop finds an eligible witness of failure of Condition I. -/
def allCutsFindPath (adjacent : Edges O) (spouses colliders roots : Vertices O) : Prop :=
  ∃ side, p.hiddenCut side ∧ ∃ n cs w,
    PathShape adjacent spouses colliders roots n cs w ∧
      Subset (pathNeeded n cs) (p.cutCandidates spouses colliders side)

/-- Proposition 7(ii), using the existing feasibility theorem for part (i). -/
theorem conditionI_failure_iff_terminal_graph {valid : Vertices O → Prop}
    {adjacent : Edges O} {spouses colliders roots : Vertices O}
    (semantics : p.TerminalFeasibility valid)
    (validAllowed : ∀ z, valid z → Subset z p.allowed) :
    ConditionIFails valid adjacent spouses colliders roots ↔
      ∃ n cs w, PathShape adjacent spouses colliders roots n cs w ∧
        Subset (pathNeeded n cs) p.allowed ∧
          ¬ Reach (p.constraint (pathNeeded n cs)) p.outcome p.treatment := by
  constructor
  · rintro ⟨n, cs, w, shape, z, validZ, contained⟩
    have allowed : Subset (pathNeeded n cs) p.allowed :=
      fun {_} h => validAllowed z validZ (contained h)
    exact ⟨n, cs, w, shape, allowed, (semantics _ allowed).mp ⟨z, validZ, contained⟩⟩
  · rintro ⟨n, cs, w, shape, allowed, disconnected⟩
    exact ⟨n, cs, w, shape, (semantics _ allowed).mpr disconnected⟩

theorem conditionI_failure_iff_all_cuts {valid : Vertices O → Prop}
    {adjacent : Edges O} {spouses colliders roots : Vertices O}
    (semantics : p.TerminalFeasibility valid)
    (validAllowed : ∀ z, valid z → Subset z p.allowed) :
    ConditionIFails valid adjacent spouses colliders roots ↔
      p.allCutsFindPath adjacent spouses colliders roots := by
  constructor
  · rintro ⟨n, cs, w, shape, z, validZ, contained⟩
    have allowed : Subset (pathNeeded n cs) p.allowed :=
      fun {_} h => validAllowed z validZ (contained h)
    obtain ⟨side, isCut, available⟩ :=
      (p.valid_containing_iff_hidden_cut semantics allowed).mp ⟨z, validZ, contained⟩
    exact ⟨side, isCut, n, cs, w, shape, fun {_} h =>
      ⟨p.pathNeeded_relevant shape allowed h, (available h).2⟩⟩
  · rintro ⟨side, isCut, n, cs, w, shape, inCandidates⟩
    have available : Subset (pathNeeded n cs) (p.available side) :=
      fun {_} h => ⟨(inCandidates h).1.1, (inCandidates h).2⟩
    have allowed : Subset (pathNeeded n cs) p.allowed := fun {_} h => (available h).1
    exact ⟨n, cs, w, shape,
      (p.valid_containing_iff_hidden_cut semantics allowed).mpr ⟨side, isCut, available⟩⟩

end NPAdjustment.HiddenTerminalCuts.TerminalProblem

namespace NPAdjustment.AllHiddenCuts

open CtfLean.BowDownward CtfLean.MSeparation
open NPAdjustment.ConditionII NPAdjustment.ConditionIPath
open NPAdjustment.HiddenTerminalCuts NPAdjustment.OrdinaryProjectionAdapter
open NPAdjustment.ProjectionAdjustmentInterface NPAdjustment.ProjectedConditionICuts
open NPAdjustment.TerminalSemantics
open NPAdjustment.RestrictedBackdoorProjection (Backdoor)

variable {V : Type}

private abbrev valid (e : Rel V) (a y : V) (obs : V → Prop) :=
  DagAdjustmentCompletion.Valid (Backdoor e a y) a y (Allowed e a y obs)

variable {e : Rel V} {obs : V → Prop} {a y : V}

/-- The initial feasibility test, using the baseline terminal graph. -/
theorem exists_valid_iff_baseline_disconnected
    (irrefl : ∀ v, ¬ e v v) (different : a ≠ y) (causal : Ancestor e a y) :
    let p := terminalProblem e a y obs
    (∃ z, valid e a y obs z) ↔ ¬ Reach p.baseline p.outcome p.treatment := by
  let p := terminalProblem e a y obs
  have noRequirements : p.constraint (fun _ => False) = p.baseline := by
    funext s t
    change (p.baseline s t ∨ ∃ q, False ∧ p.vertexEdges q s t) = p.baseline s t
    simp
  have feasibility := terminal_feasibility e a y obs irrefl different causal
    (fun _ => False) (fun _ h => h.elim)
  change (∃ z, valid e a y obs z ∧ Subset (fun _ => False) z) ↔
    ¬ Reach (p.constraint (fun _ => False)) p.outcome p.treatment at feasibility
  rw [noRequirements] at feasibility
  exact ⟨fun ⟨z, hz⟩ => feasibility.mp ⟨z, hz, fun _ h => h.elim⟩,
    fun h => let ⟨z, hz, _⟩ := feasibility.mpr h; ⟨z, hz⟩⟩

private theorem failure_iff_full_path (rank : V → Nat)
    (ranked : ∀ {s t}, e s t → rank s < rank t)
    (ha : obs a) (hy : obs y) (different : a ≠ y) :
    let g := projection e obs
    (¬ ConditionI g a y) ↔
      TerminalProblem.ConditionIFails (valid e a y obs) (Adjacent g)
        (ExcludedBoundary g a y) (RungeColliders g a y) (CausalRoot g a y) := by
  let g := projection e obs
  let projected := fun z : V → Prop => (∀ v, z v → obs v) ∧
    (∀ v, z v → Eligible g a y v) ∧ MSeparated (backdoor g a (CausalRoot g a y)) z a y
  have same : projected = valid e a y obs := by
    funext z
    apply propext
    constructor
    · rintro ⟨support, validZ⟩
      exact (full_valid_iff_projected rank ranked ha hy different support).mpr validZ
    · intro validZ
      have support : ∀ v, z v → obs v := fun _ member => (validZ.1 member).1
      exact ⟨support, (full_valid_iff_projected rank ranked ha hy different support).mp validZ⟩
  have paths := condition_i_path_iff g a y projected
  change ObservedFailure e a y obs ↔
    TerminalProblem.ConditionIFails projected (Adjacent g)
      (ExcludedBoundary g a y) (RungeColliders g a y) (CausalRoot g a y) at paths
  rw [same] at paths
  exact observed_failure_iff_not_condition_i.symm.trans paths

/-- Proposition 7(ii) for the projected paths of the manuscript. -/
theorem condition_i_failure_iff_terminal_graph
    (rank : V → Nat) (ranked : ∀ {s t}, e s t → rank s < rank t)
    (ha : obs a) (hy : obs y) (different : a ≠ y) (causal : Ancestor e a y) :
    let g := projection e obs
    let p := terminalProblem e a y obs
    (¬ ConditionI g a y) ↔
      ∃ n cs w, PathShape (Adjacent g) (ExcludedBoundary g a y) (RungeColliders g a y)
        (CausalRoot g a y) n cs w ∧ Subset (pathNeeded n cs) p.allowed ∧
          ¬ Reach (p.constraint (pathNeeded n cs)) p.outcome p.treatment := by
  have irrefl : ∀ v, ¬ e v v := fun v edge => Nat.lt_irrefl (rank v) (ranked edge)
  exact (failure_iff_full_path rank ranked ha hy different).trans
    ((terminalProblem e a y obs).conditionI_failure_iff_terminal_graph
      (terminal_feasibility e a y obs irrefl different causal) (fun _ hz => hz.1))

theorem condition_i_failure_iff_all_cuts
    (rank : V → Nat) (ranked : ∀ {s t}, e s t → rank s < rank t)
    (ha : obs a) (hy : obs y) (different : a ≠ y) (causal : Ancestor e a y) :
    let g := projection e obs
    (¬ ConditionI g a y) ↔ (terminalProblem e a y obs).allCutsFindPath (Adjacent g)
      (ExcludedBoundary g a y) (RungeColliders g a y) (CausalRoot g a y) := by
  have irrefl : ∀ v, ¬ e v v := fun v edge => Nat.lt_irrefl (rank v) (ranked edge)
  exact (failure_iff_full_path rank ranked ha hy different).trans
    ((terminalProblem e a y obs).conditionI_failure_iff_all_cuts
      (terminal_feasibility e a y obs irrefl different causal) (fun _ hz => hz.1))

/-- Graphical acceptance of Algorithm 1, in order: feasibility, Condition II,
and absence of an all-cut witness of failure of Condition I. -/
def Accepts (e : Rel V) (a y : V) (obs : V → Prop) : Prop :=
  let g := projection e obs
  let p := terminalProblem e a y obs
  (¬ Reach p.baseline p.outcome p.treatment) ∧
    SetSeparated (dag e) a (Difference (Runge g a y) (SSR g a y)) (SSR g a y) ∧
    ¬ p.allCutsFindPath (Adjacent g) (ExcludedBoundary g a y) (RungeColliders g a y)
      (CausalRoot g a y)

theorem accepts_iff_exists_valid_and_conditions
    (rank : V → Nat) (ranked : ∀ {s t}, e s t → rank s < rank t)
    {bound : Nat} (bounded : ∀ v, rank v ≤ bound)
    (ha : obs a) (hy : obs y) (different : a ≠ y) (causal : Ancestor e a y) :
    let g := projection e obs
    Accepts e a y obs ↔ (∃ z, valid e a y obs z) ∧ ConditionI g a y ∧
      OriginalII g a y (Runge g a y) (RungeColliders g a y) := by
  have irrefl : ∀ v, ¬ e v v := fun v edge => Nat.lt_irrefl (rank v) (ranked edge)
  have feasibility := exists_valid_iff_baseline_disconnected (obs := obs) irrefl different causal
  have conditionI := condition_i_failure_iff_all_cuts rank ranked ha hy different causal
  constructor
  · rintro ⟨disconnected, separated, noPath⟩
    obtain ⟨z, hz⟩ := feasibility.mpr disconnected
    have conditionII := FullDAGSufficiency.condition_ii_iff_full_dag_separation_of_valid
      rank ranked bounded ha hy different causal hz
    exact ⟨⟨z, hz⟩, Classical.not_not.mp (fun fails => noPath (conditionI.mp fails)),
      conditionII.mpr separated⟩
  · rintro ⟨⟨z, hz⟩, first, second⟩
    have conditionII := FullDAGSufficiency.condition_ii_iff_full_dag_separation_of_valid
      rank ranked bounded ha hy different causal hz
    exact ⟨feasibility.mp ⟨z, hz⟩, conditionII.mp second, fun found => conditionI.mpr found first⟩

/-- The return value of the specification of Algorithm 1: the Runge set on
acceptance and `none` on rejection. -/
noncomputable def result (e : Rel V) (a y : V) (obs : V → Prop) : Option (V → Prop) := by
  classical
  exact if Accepts e a y obs then some (Runge (projection e obs) a y) else none

theorem result_eq_some_iff (z : V → Prop) :
    result e a y obs = some z ↔ Accepts e a y obs ∧ z = Runge (projection e obs) a y := by
  classical
  by_cases h : Accepts e a y obs
  · simp [result, h, eq_comm]
  · simp [result, h]

/-- The class of valid supersets with additions separated from treatment. -/
def equivalentSets (e : Rel V) (a y : V) (obs z : V → Prop) : Prop :=
  let runge := Runge (projection e obs) a y
  valid e a y obs z ∧ Subset runge z ∧ SetSeparated (dag e) a (Difference z runge) runge

section UniformOutput

variable {ModelIndex Score : Type*} [Preorder Score]
variable {loss : ModelIndex → (V → Prop) → Score}

theorem result_eq_some_iff_least_uniform
    (rank : V → Nat) (ranked : ∀ {s t}, e s t → rank s < rank t)
    {bound : Nat} (bounded : ∀ v, rank v ≤ bound)
    (ha : obs a) (hy : obs y) (different : a ≠ y) (causal : Ancestor e a y)
    (comparison : (∃ z, valid e a y obs z) →
      CandidateComparison (valid e a y obs) (equivalentSets e a y obs) loss
        (Runge (projection e obs) a y))
    (conditions : (∃ z, valid e a y obs z) →
      let g := projection e obs
      ConditionComparison (valid e a y obs) loss (Runge g a y) (ConditionI g a y)
        (OriginalII g a y (Runge g a y) (RungeColliders g a y)))
    (z : V → Prop) :
    result e a y obs = some z ↔
      Uniform (valid e a y obs) loss z ∧
        ∀ z', Uniform (valid e a y obs) loss z' → Subset z z' := by
  have acceptance := accepts_iff_exists_valid_and_conditions rank ranked bounded ha hy different causal
  rw [result_eq_some_iff]
  constructor
  · rintro ⟨accepted, rfl⟩
    obtain ⟨feasible, first, second⟩ := acceptance.mp accepted
    refine ⟨(conditions feasible).sufficient first second, ?_⟩
    intro z' optimal
    exact ((uniform_iff_mem_and_candidate (comparison feasible) z').mp optimal).1.2.1
  · rintro ⟨optimal, least⟩
    have feasible : ∃ z, valid e a y obs z := ⟨z, optimal.1⟩
    obtain ⟨member, rungeOptimal⟩ :=
      (uniform_iff_mem_and_candidate (comparison feasible) z).mp optimal
    obtain ⟨first, second⟩ := (uniform_candidate_iff_conditions (conditions feasible)).mp rungeOptimal
    refine ⟨acceptance.mpr ⟨feasible, first, second⟩, ?_⟩
    funext v
    exact propext ⟨fun hv => least _ rungeOptimal hv, fun hv => member.2.1 hv⟩

theorem result_eq_none_iff_no_uniform
    (rank : V → Nat) (ranked : ∀ {s t}, e s t → rank s < rank t)
    {bound : Nat} (bounded : ∀ v, rank v ≤ bound)
    (ha : obs a) (hy : obs y) (different : a ≠ y) (causal : Ancestor e a y)
    (comparison : (∃ z, valid e a y obs z) →
      CandidateComparison (valid e a y obs) (equivalentSets e a y obs) loss
        (Runge (projection e obs) a y))
    (conditions : (∃ z, valid e a y obs z) →
      let g := projection e obs
      ConditionComparison (valid e a y obs) loss (Runge g a y) (ConditionI g a y)
        (OriginalII g a y (Runge g a y) (RungeColliders g a y))) :
    result e a y obs = none ↔ ¬ ∃ z, Uniform (valid e a y obs) loss z := by
  classical
  have acceptance := accepts_iff_exists_valid_and_conditions rank ranked bounded ha hy different causal
  have existence : Accepts e a y obs ↔ ∃ z, Uniform (valid e a y obs) loss z := by
    constructor
    · intro accepted
      obtain ⟨feasible, first, second⟩ := acceptance.mp accepted
      exact ⟨_, (conditions feasible).sufficient first second⟩
    · rintro ⟨z, optimal⟩
      have feasible : ∃ z, valid e a y obs z := ⟨z, optimal.1⟩
      have rungeOptimal := (candidate_completeness (comparison feasible)).mp ⟨z, optimal⟩
      obtain ⟨first, second⟩ :=
        (uniform_candidate_iff_conditions (conditions feasible)).mp rungeOptimal
      exact acceptance.mpr ⟨feasible, first, second⟩
  by_cases accepted : Accepts e a y obs <;> simp [result, accepted, ← existence]

end UniformOutput

/-- Theorem 8's bound on the number of all hidden cuts. Each cut is determined
by its bits on hidden vertices because it fixes the treatment and outcome bits. -/
theorem hidden_cut_encard_le [Fintype V] {obs : V → Prop} [DecidablePred obs]
    (e : Rel V) (a y : V) :
    {cut | (terminalProblem e a y obs).hiddenCut cut}.encard ≤
      ((2 ^ Fintype.card {v // ¬ obs v} : ℕ) : ℕ∞) := by
  classical
  let p := terminalProblem e a y obs
  let restrict : (Term obs a y → Bool) → {u // ¬ obs u} → Bool :=
    fun cut u => cut ⟨u.val, .inl u.property⟩
  have injective : Set.InjOn restrict {cut | p.hiddenCut cut} := by
    intro c₁ h₁ c₂ h₂ same
    funext t
    rcases t.property with hidden | isA | isY
    · exact congrFun same ⟨t.val, hidden⟩
    · have ht : t = p.treatment := Subtype.ext isA
      rw [ht, h₁.1, h₂.1]
    · have ht : t = p.outcome := Subtype.ext isY
      rw [ht, h₁.2.1, h₂.2.1]
  calc {cut | p.hiddenCut cut}.encard
      = (restrict '' {cut | p.hiddenCut cut}).encard := injective.encard_image.symm
    _ ≤ (Set.univ : Set ({u // ¬ obs u} → Bool)).encard :=
      Set.encard_le_encard (Set.subset_univ _)
    _ = ((2 ^ Fintype.card {v // ¬ obs v} : ℕ) : ℕ∞) := by
      rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_bool]

end NPAdjustment.AllHiddenCuts
