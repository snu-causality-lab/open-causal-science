import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.Zero

set_option linter.unusedSectionVars false

/-!
# One required response value per variable

Algorithm 2, line 4 of the revised graphical manuscript. The `Past` input
already records the normalized query. Only `some` entries are requirements.
A repeated variable alone does not warrant calling structural zero detection.

The proof uses the existing equality closure, random-function SCM and PAST
sum of `Zero`. It requires no spare domain values or graph search assumptions
to construct the positive witness.
-/

namespace Mec.CtfMec.SingleValue

open Mec Mec.CtfMec.Merge Mec.CtfMec.Zero LabLean.Pmg

variable {n m : ℕ} {X : Fin n → Type} {R : Past X m}
variable {P : PMG n} {M0 : ADMG n}

/-- The revised guard. Tagging a response by its variable makes comparison
well-typed even when the observed domains differ. -/
def DifferentRequired (R : Past X m) : Prop :=
  ∃ (i j : Fin m) (x : X (R.var i)) (y : X (R.var j)),
    i < j ∧ R.var i = R.var j ∧ R.value i = some x ∧ R.value j = some y ∧
      (⟨R.var i, x⟩ : Σ t, X t) ≠ ⟨R.var j, y⟩

theorem required_agree (single : ¬ DifferentRequired R)
    {i j : Fin m} {x : X (R.var i)} {y : X (R.var j)}
    (hv : R.var i = R.var j) (hx : R.value i = some x) (hy : R.value j = some y) :
    (⟨R.var i, x⟩ : Σ t, X t) = ⟨R.var j, y⟩ := by
  rcases lt_trichotomy i j with hij | hij | hij
  · by_contra ne
    exact single ⟨i, j, x, y, hij, hv, hx, hy, ne⟩
  · subst j
    have e := Option.some.inj (hx.symm.trans hy)
    rw [e]
  · by_contra ne
    exact single ⟨j, i, y, x, hij, hv.symm, hy, hx, Ne.symm ne⟩

/-- Pull an assignment on variables back to all PAST positions. -/
def lift (R : Past X m) (a : ∀ t, X t) : R.Assignment := fun i => a (R.var i)

theorem tagged_lift (R : Past X m) (a : ∀ t, X t) {i j : Fin m} (hv : R.var i = R.var j) :
    (⟨R.var i, lift R a i⟩ : Σ t, X t) = ⟨R.var j, lift R a j⟩ :=
  congrArg (fun t => (⟨t, a t⟩ : Σ t, X t)) hv

variable [∀ t, Inhabited (X t)]

/-- Construct a common value at every requested variable and use the
domain's default value only at variables without a requirement. -/
theorem single_iff_exists :
    ¬ DifferentRequired R ↔ ∃ a : ∀ t, X t, R.Admissible (lift R a) := by
  constructor
  · intro single
    classical
    let requires := fun (t : Fin n) (z : X t) =>
      ∃ (i : Fin m) (x : X (R.var i)), R.value i = some x ∧
        (⟨R.var i, x⟩ : Σ s, X s) = ⟨t, z⟩
    let a : ∀ t, X t := fun t =>
      if h : ∃ z, requires t z then Classical.choose h else default
    refine ⟨a, ?_⟩
    intro i x hx
    have h : ∃ z, requires (R.var i) z := ⟨x, i, x, hx, rfl⟩
    have ha : a (R.var i) = Classical.choose h := dite_eq_left h
    obtain ⟨j, y, hy, he⟩ := Classical.choose_spec h
    have hv : R.var j = R.var i := congrArg Sigma.fst he
    have eq := he.symm.trans (required_agree single hv hy hx)
    exact ha.trans (eq_of_heq (Sigma.mk.inj eq).2)
  · rintro ⟨a, adm⟩ ⟨i, j, x, y, _, hv, hx, hy, ne⟩
    apply ne
    rw [← adm i x hx, ← adm j y hy]
    exact tagged_lift R a hv

theorem lift_consistent (R : Past X m) (a : ∀ t, X t) (A : Fin n → Finset (Fin n)) :
    Consistent R A (lift R a) :=
  fun _ _ hv _ => tagged_lift R a hv

/-- Stronger than a successful terminal branch. No parent sets can force
a conflict when line 4 is false, even if PAST contains repeated variables. -/
theorem no_conflict (single : ¬ DifferentRequired R) (A : Fin n → Finset (Fin n)) :
    ¬ ForcedConflict R A := by
  obtain ⟨a, adm⟩ := single_iff_exists.mp single
  exact not_conflict_of_consistent adm (lift_consistent R a A)

/-- Guarding the structural zero test preserves its decision. A covered
representative suffices to rule out an empty family of terminal graphs. -/
theorem guarded_zero_iff (hP : IsPAG P M0) {T : PMG n → Prop}
    (search : Search R M0 T) :
    (DifferentRequired R ∧ ∀ Q, T Q → ForcedConflict R (possPa Q)) ↔
    ∀ Q, T Q → ForcedConflict R (possPa Q) := by
  refine ⟨fun h => h.2, fun allConf => ⟨?_, allConf⟩⟩
  by_contra single
  obtain ⟨Q, hQ, _⟩ := search.cover M0 (MEC.refl hP.1)
  exact no_conflict single (possPa Q) (allConf Q hQ)

variable [∀ t, Fintype (X t)] [∀ t, DecidableEq (X t)]

/-- The same constant-table realization works for all worlds, including
worlds with intervention values supplied at this exogenous realization. -/
theorem const_response (G : ADMG n) (hG : G.WF) (a : ∀ t, X t)
    (T : Finset (Fin n)) (x : ∀ t, X t) (w : Fin n) (hw : w ∉ T) :
    (rfSCM G hG).toMech.resp T x (constRoot G a) w = a w := by
  rw [Mech.resp_of_not_mem hw]
  rfl

/-- Direct query positivity before the PAST sum. Values fed to the
intervention targets may be arbitrary functions of the same root draw.
The non-self-intervention hypothesis is needed only for queried outputs. -/
theorem query_pos (single : ¬ DifferentRequired R) (G : ADMG n) (hG : G.WF)
    (T : Fin m → Finset (Fin n)) (x : Fin m → (∀ l, RootU G X l) → ∀ t, X t)
    (effective : ∀ i y, R.value i = some y → R.var i ∉ T i) :
    0 < @SCM.P n X (Roots n) (RootU G X) _ _ _ (rfSCM G hG)
      (fun u => ∀ i y, R.value i = some y →
        (rfSCM G hG).toMech.resp (T i) (x i u) u (R.var i) = y) (Classical.decPred _) := by
  obtain ⟨a, adm⟩ := single_iff_exists.mp single
  refine P_pos _ (rf_prob_pos G hG) _ (u₀ := constRoot G a) ?_
  intro i y hy
  exact (const_response G hG a _ _ _ (effective i y hy)).trans (adm i y hy)

/-- Explicit admissible PAST assignment and positive-mass exogenous
realization, with all parent symbols evaluated by the existing Past API. -/
theorem constant_witness (single : ¬ DifferentRequired R) (hP : IsPAG P M0)
    (G : ADMG n) (hG : G.WF) :
    ∃ a : ∀ t, X t, R.Admissible (lift R a) ∧
      0 < (rfSCM G hG).prob (constRoot G a) ∧
      ∀ i, R.Holds (rfSCM G hG).toMech (possPa P) (lift R a) (constRoot G a) i := by
  obtain ⟨a, adm⟩ := single_iff_exists.mp single
  refine ⟨a, adm, rf_prob_pos G hG _, fun i => ?_⟩
  exact const_response G hG a _ (R.parents (lift R a) i) _ (self_notMem_possPa hP _)

/-- Every compatible diagram supports a strictly positive PAST sum on
the original finite domains. -/
theorem pastSum_pos (single : ¬ DifferentRequired R) (hP : IsPAG P M0)
    {G : ADMG n} (hG : G.WF) (hmag : MEC M0 G.mag) :
    0 < pastSum R P (rfSCM G hG) := by
  obtain ⟨a, adm⟩ := single_iff_exists.mp single
  exact rf_pastSum_pos hP hG hmag adm (lift_consistent R a _)

/-- Keep the probability expression behind a predicate when specializing
to a concrete finite model, so elaboration need not compare expanded sums. -/
def PositiveOnReference (R : Past X m) (hP : IsPAG P M0) : Prop :=
  0 < pastSum R P (rfSCM M0 hP.1.wf)

/-- A witness supplied by the PAG itself, with no assumed diagram, no
fresh labels and no completeness hypotheses on a search procedure. -/
theorem skip_zero (single : ¬ DifferentRequired R) (hP : IsPAG P M0) :
    (rfSCM (X := X) M0 hP.1.wf).toMech.CompatPAG M0 ∧
    (∀ v : ∀ t, X t, 0 < @SCM.P n X (Roots n) (RootU M0 X) _ _ _
      (rfSCM M0 hP.1.wf)
      (fun u => (rfSCM M0 hP.1.wf).toMech.resp ∅ v u = v) (Classical.decPred _)) ∧
    PositiveOnReference R hP := by
  have hm : MEC M0 M0.mag := by
    rw [ADMG.mag_self hP.1]
    exact MEC.refl hP.1
  exact ⟨rf_compat _ _ hm, rf_observational_pos _ _, pastSum_pos single hP hP.1.wf hm⟩

/-- Project positivity while the domains and graph are still abstract. -/
theorem reference_positive (single : ¬ DifferentRequired R) (hP : IsPAG P M0) :
    PositiveOnReference R hP :=
  (skip_zero single hP).2.2

/-- In Figure 2, C is required to be true under two different inputs at A.
The Boolean domain of C has no two fresh values available. -/
def repeatedC : Past (fun _ : Fin 4 => Bool) 2 :=
  ⟨fun _ => Fig2.C, fun _ => some true,
   fun i t => .spec ⟨t, decide (i = 1 ∧ t = Fig2.A)⟩⟩

theorem repeatedC_example :
    repeatedC.WellFormed ∧ Repeated repeatedC Fig2.C ∧
    ¬ DifferentRequired repeatedC ∧
    (∀ A, ¬ ForcedConflict repeatedC A) := by
  have single : ¬ DifferentRequired repeatedC := by
    refine single_iff_exists.mpr ⟨fun _ => true, ?_⟩
    intro i y hy
    exact Option.some.inj hy
  exact ⟨fun _ _ => rfl, ⟨0, 1, by decide, rfl, rfl⟩, single,
    no_conflict single⟩

end Mec.CtfMec.SingleValue
