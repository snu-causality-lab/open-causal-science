import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.DagAdjustmentCompletion
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.ConditionIIEquivalence
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.OrdinaryProjectionAdapter
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.DagSCM

/-!
# The global Markov link for the full DAG of the nonparametric-adjustment paper

The probability theorems of the paper (Lemma 9 and the variance formulas of App. A.3) take
conditional independences `CondIndepFun` as hypotheses, and its graph theorems conclude
separations `SetSeparated (dag e) a D C` in the full DAG.  This module joins them for the
paper's model, distributions that factorize according to the full DAG, represented by a
structural model with independent noise (`Adjustment.GlobalMarkov.IsDagSCM`):

* `toDAG`: a ranked relation on `Fin n` as a public `OpenCausalScience.DAG` with distinct ranks;
* `dconnected_iff_mconnected`: the paper's m-connection in `dag e` (CTF marked walks) is the
  public d-connection, through the paper's moral criterion
  (`DagAdjustmentCompletion.separated_iff_moral_disconnected`) and the public
  `Moralization.Query.dConnection_iff_moralConnection`;
* `condIndep_of_setSeparated`: a separation `SetSeparated (dag e) a D C` gives
  `X_a ⊥ X_D | X_C` (`Adjustment.GlobalMarkov.scm_global_markov`).
-/

open MeasureTheory ProbabilityTheory

namespace NPAdjustment.GlobalMarkovLink

open CtfLean.BowDownward CtfLean.MSeparation
open NPAdjustment.ConditionII NPAdjustment.HiddenTerminalCuts NPAdjustment.DagAdjustmentCompletion
open NPAdjustment.OrdinaryProjectionAdapter (dag)
open OpenCausalScience OpenCausalScience.Probability
open OpenCausalScience.Papers.KimEtAl2026.BayesBallCorrectness (Conditioning DConnected)
open OpenCausalScience.Moralization (Query)
open Adjustment.GlobalMarkov

variable {n : ℕ}

/-- A ranked relation on `Fin n` as a public DAG; the ranks `v + r v · n` are distinct. -/
noncomputable def toDAG (e : Rel (Fin n)) (r : Fin n → ℕ) (ranked : ∀ {x z}, e x z → r x < r z) :
    DAG n := by
  classical
  exact ⟨fun i j => decide (e i j), fun i => i.val + r i * n, fun u v h => by
    show u.val + r u * n < v.val + r v * n
    have hr := ranked (of_decide_eq_true h)
    have step : (r u + 1) * n ≤ r v * n := Nat.mul_le_mul_right n hr
    rw [Nat.add_mul, Nat.one_mul] at step
    have := u.isLt
    omega⟩

variable {e : Rel (Fin n)} {r : Fin n → ℕ} {ranked : ∀ {x z}, e x z → r x < r z}

theorem toDAG_edge {i j : Fin n} : (toDAG e r ranked).edge i j = true ↔ e i j := by
  classical
  simp [toDAG]

theorem toDAG_distinct_rank : ∀ u v, (toDAG e r ranked).rank u = (toDAG e r ranked).rank v → u = v := by
  intro u v h
  have h' : u.val + r u * n = v.val + r v * n := h
  have hu : (u.val + r u * n) % n = u.val := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
  have hv : (v.val + r v * n) % n = v.val := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.isLt]
  apply Fin.ext
  rw [← hu, ← hv, h']

theorem ancestor_to_public {x y : Fin n} (path : Ancestor e x y) :
    Moralization.Ancestor (toDAG e r ranked) x y := by
  induction path with
  | refl => exact Or.inl rfl
  | @tail p y' _ edge ih =>
    have he : (toDAG e r ranked).edge p y' = true := toDAG_edge.mpr edge
    rcases ih with same | walk
    · subst same
      exact Or.inr (.single he)
    · exact Or.inr (.extend walk he)

theorem ancestor_of_public {x y : Fin n} (path : Moralization.Ancestor (toDAG e r ranked) x y) :
    Ancestor e x y := by
  rcases path with same | walk
  · subst same
    exact .refl _
  · induction walk with
    | single h => exact .tail (.refl _) (toDAG_edge.mp h)
    | extend _ h ih => exact .tail ih (toDAG_edge.mp h)

/-- The indicator mask of a predicate. -/
noncomputable def mask (C : Fin n → Prop) : CI.Mask n := by
  classical
  exact fun i => decide (C i)

theorem mask_true {C : Fin n → Prop} {i : Fin n} : mask C i = true ↔ C i := by
  classical
  simp [mask]

theorem single_true {a i : Fin n} : CI.single a i = true ↔ i = a := by
  simp [CI.single]

/-- The query with endpoints `a`, `t` and conditioning set `C`. -/
noncomputable def pairQuery (G : DAG n) (a t : Fin n) (C : Fin n → Prop) : Query G :=
  ⟨CI.single a, CI.single t, Conditioning.ofPredicate G (mask C)⟩

theorem relevant_iff_closure {a t v : Fin n} {C : Fin n → Prop} :
    (pairQuery (toDAG e r ranked) a t C).relevant v ↔
      AncestorClosure (dagView e) a t C v := by
  rw [Query.relevant_iff]
  constructor
  · rintro ⟨w, hw, path⟩
    refine ⟨w, ?_, ancestor_of_public path⟩
    change CI.single a w = true ∨ CI.single t w = true ∨ mask C w = true at hw
    rcases hw with h | h | h
    · exact .inl (single_true.mp h)
    · exact .inr (.inl (single_true.mp h))
    · exact .inr (.inr (mask_true.mp h))
  · rintro ⟨w, hw, path⟩
    refine ⟨w, ?_, ancestor_to_public path⟩
    show CI.single a w = true ∨ CI.single t w = true ∨ mask C w = true
    rcases hw with h | h | h
    · exact .inl (single_true.mpr h)
    · exact .inr (.inl (single_true.mpr h))
    · exact .inr (.inr (mask_true.mpr h))

theorem moralEdge_iff {a t u v : Fin n} {C : Fin n → Prop} :
    (pairQuery (toDAG e r ranked) a t C).MoralEdge u v ↔
      Residual (MoralEdge e (AncestorClosure (dagView e) a t C)) C u v := by
  have outside : ∀ w, (pairQuery (toDAG e r ranked) a t C).condition.member w = false ↔ ¬ C w := by
    intro w
    change mask C w = false ↔ ¬ C w
    rw [← Bool.not_eq_true, mask_true]
  constructor
  · rintro ⟨hu, hv, ou, ov, ne, conn⟩
    refine ⟨⟨ne, relevant_iff_closure.mp hu, relevant_iff_closure.mp hv, ?_⟩,
      (outside u).mp ou, (outside v).mp ov⟩
    rcases conn with h | h | ⟨c, hc, hu', hv'⟩
    · exact .inl (toDAG_edge.mp h)
    · exact .inr (.inl (toDAG_edge.mp h))
    · exact .inr (.inr ⟨c, relevant_iff_closure.mp hc, toDAG_edge.mp hu', toDAG_edge.mp hv'⟩)
  · rintro ⟨⟨ne, hu, hv, conn⟩, ou, ov⟩
    refine ⟨relevant_iff_closure.mpr hu, relevant_iff_closure.mpr hv, (outside u).mpr ou,
      (outside v).mpr ov, ne, ?_⟩
    rcases conn with h | h | ⟨c, hc, hu', hv'⟩
    · exact .inl (toDAG_edge.mpr h)
    · exact .inr (.inl (toDAG_edge.mpr h))
    · exact .inr (.inr ⟨c, relevant_iff_closure.mpr hc, toDAG_edge.mpr hu', toDAG_edge.mpr hv'⟩)

theorem residual_symm {within C : Fin n → Prop} {x y : Fin n}
    (h : Residual (MoralEdge e within) C x y) : Residual (MoralEdge e within) C y x := by
  obtain ⟨⟨ne, hx, hy, conn⟩, cx, cy⟩ := h
  refine ⟨⟨ne.symm, hy, hx, ?_⟩, cy, cx⟩
  rcases conn with h | h | ⟨c, hc, h1, h2⟩
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr ⟨c, hc, h2, h1⟩)

theorem moralWalk_snoc {Q : Query (toDAG e r ranked)} {x y z : Fin n}
    (walk : Q.MoralWalk x y) (edge : Q.MoralEdge y z) : Q.MoralWalk x z := by
  induction walk with
  | nil => exact .cons edge (.nil _)
  | cons first _ ih => exact .cons first (ih edge)

theorem moralWalk_iff_reach {a t x y : Fin n} {C : Fin n → Prop} :
    (pairQuery (toDAG e r ranked) a t C).MoralWalk x y ↔
      Reach (Residual (MoralEdge e (AncestorClosure (dagView e) a t C)) C) x y := by
  constructor
  · intro walk
    induction walk with
    | nil => exact .refl
    | cons edge _ ih => exact Reach.append (.step .refl (.inl (moralEdge_iff.mp edge))) ih
  · intro reach
    induction reach with
    | refl => exact .nil _
    | step _ edge ih =>
      rcases edge with forward | backward
      · exact moralWalk_snoc ih (moralEdge_iff.mpr forward)
      · exact moralWalk_snoc ih (moralEdge_iff.mpr (residual_symm backward))

/-- The paper's m-connection in the full DAG is the public d-connection. -/
theorem dconnected_iff_mconnected {a t : Fin n} {C : Fin n → Prop} (different : a ≠ t)
    (aC : ¬ C a) (tC : ¬ C t) :
    DConnected (Conditioning.ofPredicate (toDAG e r ranked) (mask C)) a t ↔
      MConnected (dagView e) C a t := by
  classical
  have irrefl : ∀ v, ¬ e v v := fun v h => Nat.lt_irrefl _ (ranked h)
  have sep := separated_iff_moral_disconnected e irrefl a t C different aC tC
  have conn : MConnected (dagView e) C a t ↔
      Reach (Residual (MoralEdge e (AncestorClosure (dagView e) a t C)) C) a t := by
    constructor
    · intro h
      by_contra hr
      exact sep.mpr hr h
    · intro hr
      by_contra hm
      exact sep.mp hm hr
  let Q := pairQuery (toDAG e r ranked) a t C
  have leftOutside : ∀ v, Q.left v = true → Q.condition.member v = false := by
    intro v hv
    have := single_true.mp hv
    subst this
    change mask C v = false
    rw [← Bool.not_eq_true, mask_true]
    exact aC
  have rightOutside : ∀ v, Q.right v = true → Q.condition.member v = false := by
    intro v hv
    have := single_true.mp hv
    subst this
    change mask C v = false
    rw [← Bool.not_eq_true, mask_true]
    exact tC
  have qd := Query.dConnection_iff_moralConnection Q leftOutside rightOutside
  have d : Q.DConnection ↔ DConnected (Conditioning.ofPredicate (toDAG e r ranked) (mask C)) a t := by
    constructor
    · rintro ⟨x, y, hx, hy, h⟩
      have ex := single_true.mp hx
      have ey := single_true.mp hy
      subst ex
      subst ey
      exact h
    · intro h
      exact ⟨a, t, single_true.mpr rfl, single_true.mpr rfl, h⟩
  have m : Q.MoralConnection ↔ Q.MoralWalk a t := by
    constructor
    · rintro ⟨x, y, hx, hy, h⟩
      have ex := single_true.mp hx
      have ey := single_true.mp hy
      subst ex
      subst ey
      exact h
    · intro h
      exact ⟨a, t, single_true.mpr rfl, single_true.mpr rfl, h⟩
  exact d.symm.trans (qd.trans (m.trans (moralWalk_iff_reach.trans conn.symm)))

/-- **Global Markov link.**  For variables generated by a structural model on the full DAG `e`
(independent noise, measurable mechanisms), a separation `SetSeparated (dag e) a D C` of the
treatment `a` from the set `D` given `C` gives Mathlib's `CondIndepFun` of `X_D` and `X_a`
given `X_C`, the form taken by the paper's comparison theorems. -/
theorem condIndep_of_setSeparated {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Fin n → Type*} [∀ i, MeasurableSpace (E i)]
    [∀ i, StandardBorelSpace (E i)] [∀ i, Nonempty (E i)] {N : Fin n → Type*}
    [∀ i, MeasurableSpace (N i)] [∀ i, StandardBorelSpace (N i)] [∀ i, Nonempty (N i)]
    {X : ∀ i, Ω → E i} {U : ∀ i, Ω → N i}
    {f : ∀ i, Coords E (parentMask (toDAG e r ranked) i) × N i → E i}
    (model : IsDagSCM P (toDAG e r ranked) X U f) {a : Fin n} {D C : Fin n → Prop}
    (aC : ¬ C a) (aD : ¬ D a) (DC : ∀ x, D x → ¬ C x)
    (separated : SetSeparated (dag e) a D C) :
    CondIndepFun (MeasurableSpace.comap (tuple X (mask C)) inferInstance)
      (measurable_tuple (measurable_of_scm model) _).comap_le (tuple X (mask D)) (X a) P := by
  let G := toDAG e r ranked
  let Q : Query G := ⟨CI.single a, mask D, Conditioning.ofPredicate G (mask C)⟩
  have leftOutside : CI.Disjoint Q.left Q.condition.member := by
    intro v hv
    have := single_true.mp hv
    subst this
    change mask C v = false
    rw [← Bool.not_eq_true, mask_true]
    exact aC
  have rightOutside : CI.Disjoint Q.right Q.condition.member := by
    intro v hv
    change mask C v = false
    rw [← Bool.not_eq_true, mask_true]
    exact DC v (mask_true.mp hv)
  have notConnected : ¬ Q.DConnection := by
    rintro ⟨x, y, hx, hy, h⟩
    have ex := single_true.mp hx
    subst ex
    have hyD : D y := mask_true.mp hy
    have different : x ≠ y := fun same => aD (same ▸ hyD)
    exact separated y hyD ((dconnected_iff_mconnected different aC (DC y hyD)).mp h)
  have ci := scm_global_markov model toDAG_distinct_rank Q leftOutside rightOutside notConnected
  have back : Measurable fun t : Coords E (CI.single a) => t ⟨a, single_true.mpr rfl⟩ :=
    measurable_pi_apply _
  exact (ci.comp back measurable_id).symm

/-- The model hypothesis of `condIndep_of_setSeparated` is satisfiable: constant variables on the
one-vertex DAG under a Dirac measure (the separation is then vacuous for `D = ∅`). -/
theorem condIndep_premises_satisfiable :
    IsDagSCM (E := fun _ => ℝ) (N := fun _ => ℝ) (Measure.dirac (0 : ℝ))
      (toDAG (n := 1) (fun _ _ => False) (fun _ => 0) (fun h => h.elim))
      (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) :=
  ⟨fun _ => measurable_const, iIndepFun.of_subsingleton, fun _ => measurable_const,
    fun _ _ => rfl⟩

end NPAdjustment.GlobalMarkovLink
