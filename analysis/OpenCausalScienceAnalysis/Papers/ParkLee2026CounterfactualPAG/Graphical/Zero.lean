import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.MergeIndices
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.Districts
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Pmg.Completion

set_option linter.unusedSectionVars false

/-!
# Structural zero detection: Lemma 3 and Proposition 1 (`zero`)

Source: `sections/03.Counterfactual_Identification.tex` (tool ④, Algorithm `alg:zero`, Lemma
`lem:zero-parent-assignment`, Proposition `prop: zero`) and `sections/Appendix_Proofs.tex`
(their proofs), manuscript `40459ca`; Appendix B.2 (membership in coNP) for the certificate.

The query is the PAST representation `R : Merge.Past X m` (Lemma 2): response `i` is the
counterfactual of `R.var i` under the intervention on its possible parents with the values
`R.par i`; `pastSum R P S` is `P(y⋆)` in the SCM `S` (Eq. `eq: past result2`).

* `Forced R A` (Eq. `eq:zero-forced-equality`): the equality closure of `zero` with parent sets
  `A` (the possible parents in a terminal PMG); `ForcedConflict R A`: two distinct specified
  values are forced equal (`zero` rejects the branch).
* `Consistent R A σ`: responses of one variable whose parent assignments agree on `A` have equal
  values, i.e. deterministic functions of the parents in `A` produce all required values.
* `not_conflict_iff` (the equality-closure part of the proof of Proposition 1): the closure has no
  conflict exactly when some admissible assignment is consistent on `A`.  The direction from a
  closure without conflict uses `m` values per domain that the query does not mention
  (`fresh`); the manuscript enlarges the domains to get them.
* `consistent_of_holds`, `rf_pastSum_pos` (the certificate of Appendix B.2): a realization of the
  PAST equalities in a compatible SCM gives a consistent assignment for the causal diagram, and
  conversely a consistent assignment for a diagram `G` whose induced MAG is in the class gives a
  compatible SCM with positive observational distribution (random functions, `rfSCM`) in which
  `P(y⋆) > 0`.
* `Search`: the terminal PMGs of a search of `zero` with the two properties of Wang, Qin and Zhou
  (2023) that the proof uses: every MAG of the class lies in `[Q]` for some terminal `Q`
  (Theorem 3 and soundness of the rules), and every terminal `Q` completes its arrows (Lemma
  16.1).
* `lemma3` (**Lemma 3**) and `prop1` (**Proposition 1**): for every search with these properties,
  `zero` returns `True` (every terminal branch has a conflict) exactly when `P(y⋆) = 0` in every
  compatible SCM.
* Unconditional instances: `prop1_mags` (the search that enumerates the MAGs of the class) and
  `prop1_pag`, `lemma3_pag` (a PAG without circle marks at the repeated variables, where `zero`
  stops at `P`).  For the search of the manuscript (local transformations), the two properties
  are Wang, Qin and Zhou's Theorem 3 and Lemma 16.1, not formalized.
-/

open Finset

namespace Mec.CtfMec.Zero

open Mec Mec.CtfMec.Merge LabLean.Pmg

variable {n m : ℕ} {X : Fin n → Type}

/-! ## The equality closure -/

/-- The forced equalities of `zero` for parent sets `A`. -/
inductive Forced (R : Past X m) (A : Fin n → Finset (Fin n)) : Sym X m → Sym X m → Prop
  | refl (a : Sym X m) : Forced R A a a
  | symm {a b : Sym X m} : Forced R A a b → Forced R A b a
  | trans {a b c : Sym X m} : Forced R A a b → Forced R A b c → Forced R A a c
  | idx (k : Fin m) : Forced R A (.idx k) (R.resp k)
  | step (i j : Fin m) : R.var i = R.var j →
      (∀ t ∈ A (R.var i), Forced R A (R.par i t) (R.par j t)) → Forced R A (R.resp i) (R.resp j)

/-- Two distinct specified values are forced equal: `zero` rejects the branch. -/
def ForcedConflict (R : Past X m) (A : Fin n → Finset (Fin n)) : Prop :=
  ∃ p q : Σ t, X t, p ≠ q ∧ Forced R A (.spec p) (.spec q)

/-- A specified value written in the PAST representation. -/
def Mentions (R : Past X m) (p : Σ t, X t) : Prop :=
  (∃ k, R.resp k = .spec p) ∨ ∃ i t, R.par i t = .spec p

/-- A response symbol or a summation index. -/
def RespSym (R : Past X m) (s : Sym X m) : Prop := ∃ k, s = .idx k ∨ s = R.resp k

theorem forced_owner {R : Past X m} {A : Fin n → Finset (Fin n)} {a b : Sym X m}
    (h : Forced R A a b) : R.owner a = R.owner b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | idx k => exact (R.owner_resp k).symm
  | step i j hv _ _ => rw [R.owner_resp, R.owner_resp, hv]

/-- Two different symbols of one class are responses or summation indices. -/
theorem forced_cases {R : Past X m} {A : Fin n → Finset (Fin n)} {a b : Sym X m}
    (h : Forced R A a b) : a = b ∨ (RespSym R a ∧ RespSym R b) := by
  induction h with
  | refl => exact Or.inl rfl
  | symm _ ih =>
    rcases ih with e | ⟨ha, hb⟩
    · exact Or.inl e.symm
    · exact Or.inr ⟨hb, ha⟩
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with e₁ | ⟨ha, hb⟩ <;> rcases ih₂ with e₂ | ⟨hb', hc⟩
    · exact Or.inl (e₁.trans e₂)
    · exact Or.inr ⟨by rw [e₁]; exact hb', hc⟩
    · exact Or.inr ⟨ha, by rw [← e₂]; exact hb⟩
    · exact Or.inr ⟨ha, hc⟩
  | idx k => exact Or.inr ⟨⟨k, Or.inl rfl⟩, ⟨k, Or.inr rfl⟩⟩
  | step i j _ _ _ => exact Or.inr ⟨⟨i, Or.inr rfl⟩, ⟨j, Or.inr rfl⟩⟩

theorem mentions_of_forced {R : Past X m} {A : Fin n → Finset (Fin n)} {k : Fin m}
    {p : Σ t, X t} (h : Forced R A (R.resp k) (.spec p)) : Mentions R p := by
  rcases forced_cases h with e | ⟨_, k', hk'⟩
  · exact Or.inl ⟨k, e⟩
  · rcases hk' with e | e
    · cases e
    · exact Or.inl ⟨k', e.symm⟩

variable [∀ t, Inhabited (X t)]

/-- Deterministic functions of the parents in `A` can produce the values `σ`: responses of one
variable whose parent assignments agree on `A` have equal values. -/
def Consistent (R : Past X m) (A : Fin n → Finset (Fin n)) (σ : R.Assignment) : Prop :=
  ∀ i j, R.var i = R.var j → (∀ t ∈ A (R.var i), R.parents σ i t = R.parents σ j t) →
    (⟨R.var i, σ i⟩ : Σ t, X t) = ⟨R.var j, σ j⟩

theorem Consistent.mono {R : Past X m} {A A' : Fin n → Finset (Fin n)} {σ : R.Assignment}
    (h : Consistent R A σ) (sub : ∀ w, A w ⊆ A' w) : Consistent R A' σ :=
  fun i j hv hpar => h i j hv fun t ht => hpar t (sub _ ht)

/-- Consistent values satisfy every forced equality (first part of the closure argument). -/
theorem forced_sound {R : Past X m} {A : Fin n → Finset (Fin n)} {σ : R.Assignment}
    (adm : R.Admissible σ) (cons : Consistent R A σ) {a b : Sym X m} (h : Forced R A a b) :
    R.ev σ a = R.ev σ b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | idx k =>
    rw [R.ev_resp adm k]
    rfl
  | step i j hv _ ih =>
    rw [R.ev_resp adm i, R.ev_resp adm j]
    exact cons i j hv fun t ht => by
      unfold Past.parents
      rw [ih t ht]

theorem not_conflict_of_consistent {R : Past X m} {A : Fin n → Finset (Fin n)} {σ : R.Assignment}
    (adm : R.Admissible σ) (cons : Consistent R A σ) : ¬ ForcedConflict R A := by
  rintro ⟨p, q, hne, h⟩
  exact hne (forced_sound adm cons h)

/-! ## A consistent assignment from a closure without conflict -/

section Fresh

variable {R : Past X m} {A : Fin n → Finset (Fin n)}

/-- Responses `k` and `l` are in one forced class. -/
def SameClass (R : Past X m) (A : Fin n → Finset (Fin n)) (k l : Fin m) : Prop :=
  Forced R A (R.resp k) (R.resp l)

/-- The least response of the forced class of response `k`. -/
noncomputable def repF (R : Past X m) (A : Fin n → Finset (Fin n)) (k : Fin m) : Fin m := by
  classical
  exact (Finset.univ.filter fun l => SameClass R A k l).min'
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Forced.refl _⟩⟩

theorem repF_forced (k : Fin m) : Forced R A (R.resp k) (R.resp (repF R A k)) := by
  classical
  have h : SameClass R A k (repF R A k) := by
    unfold repF
    exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
  exact h

theorem repF_le {k l : Fin m} (h : Forced R A (R.resp k) (R.resp l)) : repF R A k ≤ l := by
  classical
  unfold repF
  have h' : SameClass R A k l := h
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)

theorem repF_congr {k l : Fin m} (h : Forced R A (R.resp k) (R.resp l)) :
    repF R A k = repF R A l :=
  le_antisymm (repF_le (.trans h (repF_forced l))) (repF_le (.trans (.symm h) (repF_forced k)))

open Classical in
/-- The value of a response: the specified value forced on its class, or the fresh value of the
class's least response. -/
noncomputable def freshAssign (R : Past X m) (A : Fin n → Finset (Fin n))
    (fresh : (w : Fin n) → Fin m → X w) (k : Fin m) : X (R.var k) :=
  if h : ∃ p, Forced R A (R.resp k) (.spec p) then extract (R.var k) (Classical.choose h)
  else fresh (R.var k) (repF R A k)

variable (fresh : (w : Fin n) → Fin m → X w)

theorem freshAssign_fixed {k : Fin m} (h : ∃ p, Forced R A (R.resp k) (.spec p)) :
    (⟨R.var k, freshAssign R A fresh k⟩ : Σ t, X t) = Classical.choose h := by
  have own : (Classical.choose h).1 = R.var k := by
    have := forced_owner (Classical.choose_spec h)
    rw [R.owner_resp] at this
    exact this.symm
  unfold freshAssign
  rw [dif_pos h]
  exact Past.sigma_extract own

theorem freshAssign_free {k : Fin m} (h : ¬ ∃ p, Forced R A (R.resp k) (.spec p)) :
    freshAssign R A fresh k = fresh (R.var k) (repF R A k) := by
  unfold freshAssign
  rw [dif_neg h]

theorem sigma_fresh {v w : Fin n} (h : v = w) (r : Fin m) :
    (⟨v, fresh v r⟩ : Σ t, X t) = ⟨w, fresh w r⟩ := by
  subst h
  rfl

theorem fresh_inj (hinj : ∀ w, Function.Injective (fresh w)) {v w : Fin n} {r r' : Fin m}
    (h : (⟨v, fresh v r⟩ : Σ t, X t) = ⟨w, fresh w r'⟩) : r = r' := by
  obtain ⟨rfl, hh⟩ := Sigma.mk.inj h
  exact hinj v (eq_of_heq hh)

variable (noConf : ¬ ForcedConflict R A)
include noConf

theorem freshAssign_admissible : R.Admissible (freshAssign R A fresh) := by
  intro k y hy
  have hr := R.resp_of_value hy
  have back : Forced R A (.spec ⟨R.var k, y⟩) (R.resp k) := by
    rw [hr]
    exact .refl _
  have h : ∃ p, Forced R A (R.resp k) (.spec p) := ⟨_, .symm back⟩
  have heq : Classical.choose h = ⟨R.var k, y⟩ := by
    by_contra hne
    exact noConf ⟨_, _, hne, .symm (.trans back (Classical.choose_spec h))⟩
  have e := freshAssign_fixed fresh h
  rw [heq] at e
  exact eq_of_heq (Sigma.mk.inj e).2

/-- The values are constant on the forced classes of responses. -/
theorem freshAssign_const {i j : Fin m} (h : Forced R A (R.resp i) (R.resp j)) :
    (⟨R.var i, freshAssign R A fresh i⟩ : Σ t, X t) = ⟨R.var j, freshAssign R A fresh j⟩ := by
  by_cases hi : ∃ p, Forced R A (R.resp i) (.spec p)
  · have hj : ∃ p, Forced R A (R.resp j) (.spec p) :=
      ⟨_, .trans (.symm h) (Classical.choose_spec hi)⟩
    rw [freshAssign_fixed fresh hi, freshAssign_fixed fresh hj]
    by_contra hne
    exact noConf ⟨_, _, hne,
      .trans (.symm (Classical.choose_spec hi)) (.trans h (Classical.choose_spec hj))⟩
  · have hj : ¬ ∃ p, Forced R A (R.resp j) (.spec p) := fun ⟨p, hp⟩ => hi ⟨p, .trans h hp⟩
    have hv : R.var i = R.var j := by
      have := forced_owner h
      rwa [R.owner_resp, R.owner_resp] at this
    rw [freshAssign_free fresh hi, freshAssign_free fresh hj, repF_congr h]
    exact sigma_fresh fresh hv _

variable (hinj : ∀ w, Function.Injective (fresh w)) (hnew : ∀ w l, ¬ Mentions R ⟨w, fresh w l⟩)
include hinj hnew

theorem forced_of_value_eq {k : Fin m} {p : Σ t, X t} (hp : Mentions R p)
    (h : (⟨R.var k, freshAssign R A fresh k⟩ : Σ t, X t) = p) : Forced R A (.idx k) (.spec p) := by
  by_cases hk : ∃ q, Forced R A (R.resp k) (.spec q)
  · rw [freshAssign_fixed fresh hk] at h
    have spec := Classical.choose_spec hk
    rw [h] at spec
    exact .trans (.idx k) spec
  · rw [freshAssign_free fresh hk] at h
    exact (hnew (R.var k) (repF R A k) (by rw [h]; exact hp)).elim

theorem forced_of_values_eq {k l : Fin m}
    (h : (⟨R.var k, freshAssign R A fresh k⟩ : Σ t, X t) = ⟨R.var l, freshAssign R A fresh l⟩) :
    Forced R A (.idx k) (.idx l) := by
  by_cases hk : ∃ q, Forced R A (R.resp k) (.spec q)
  · have hm := mentions_of_forced (Classical.choose_spec hk)
    rw [freshAssign_fixed fresh hk] at h
    have := forced_of_value_eq fresh noConf hinj hnew hm h.symm
    exact .trans (.trans (.idx k) (Classical.choose_spec hk)) (.symm this)
  · by_cases hl : ∃ q, Forced R A (R.resp l) (.spec q)
    · have hm := mentions_of_forced (Classical.choose_spec hl)
      rw [freshAssign_fixed fresh hl] at h
      have := forced_of_value_eq fresh noConf hinj hnew hm h
      exact .trans this (.symm (.trans (.idx l) (Classical.choose_spec hl)))
    · rw [freshAssign_free fresh hk, freshAssign_free fresh hl] at h
      have hr := fresh_inj fresh hinj h
      have e : Forced R A (R.resp (repF R A k)) (R.resp (repF R A l)) := by
        rw [hr]
        exact .refl _
      exact .trans (.idx k) (.trans (repF_forced k)
        (.trans e (.trans (.symm (repF_forced l)) (.symm (.idx l)))))

theorem forced_of_ev_eq {a b : Sym X m} (ha : ∀ p, a = .spec p → Mentions R p)
    (hb : ∀ p, b = .spec p → Mentions R p)
    (h : R.ev (freshAssign R A fresh) a = R.ev (freshAssign R A fresh) b) : Forced R A a b := by
  cases a with
  | spec p =>
    cases b with
    | spec q =>
      have e : p = q := h
      subst e
      exact .refl _
    | idx l => exact .symm (forced_of_value_eq fresh noConf hinj hnew (ha p rfl) h.symm)
  | idx k =>
    cases b with
    | spec q => exact forced_of_value_eq fresh noConf hinj hnew (hb q rfl) h
    | idx l => exact forced_of_values_eq fresh noConf hinj hnew h

/-- Without a conflict, the assignment with fresh values is consistent on `A`. -/
theorem freshAssign_consistent (hW : R.WellFormed) : Consistent R A (freshAssign R A fresh) := by
  intro i j hv hpar
  apply freshAssign_const fresh noConf
  refine .step i j hv fun t ht => forced_of_ev_eq fresh noConf hinj hnew
    (fun p e => Or.inr ⟨i, t, e⟩) (fun p e => Or.inr ⟨j, t, e⟩) ?_
  have ei : R.ev (freshAssign R A fresh) (R.par i t) =
      ⟨t, R.parents (freshAssign R A fresh) i t⟩ :=
    (Past.sigma_extract ((R.ev_fst _ _).trans (hW i t))).symm
  have ej : R.ev (freshAssign R A fresh) (R.par j t) =
      ⟨t, R.parents (freshAssign R A fresh) j t⟩ :=
    (Past.sigma_extract ((R.ev_fst _ _).trans (hW j t))).symm
  rw [ei, ej, hpar t ht]

end Fresh

/-- **The equality closure of `zero`.**  With `m` values per domain that the query does not
mention, the closure with parent sets `A` has no conflict exactly when some admissible assignment
is consistent on `A`. -/
theorem not_conflict_iff {R : Past X m} (hW : R.WellFormed) (A : Fin n → Finset (Fin n))
    (fresh : (w : Fin n) → Fin m → X w) (hinj : ∀ w, Function.Injective (fresh w))
    (hnew : ∀ w l, ¬ Mentions R ⟨w, fresh w l⟩) :
    ¬ ForcedConflict R A ↔ ∃ σ, R.Admissible σ ∧ Consistent R A σ :=
  ⟨fun noConf => ⟨_, freshAssign_admissible fresh noConf,
      freshAssign_consistent fresh noConf hinj hnew hW⟩,
    fun ⟨_, adm, cons⟩ => not_conflict_of_consistent adm cons⟩

/-! ## The certificate (Appendix B.2) -/

/-- The parents of `w` in `G`. -/
def diagPa (G : ADMG n) (w : Fin n) : Finset (Fin n) := Finset.univ.filter fun x => G.dir x w = true

variable {P : PMG n} {M0 : ADMG n}

/-- A realization of the PAST equalities in a compatible SCM gives an assignment consistent on the
parents in its causal diagram. -/
theorem consistent_of_holds (hP : IsPAG P M0) {R : Past X m} {L : Type} {U : L → Type}
    [DecidableEq L] (M : Mech n X L U) (hc : M.CompatPAG M0) {σ : R.Assignment} {u : ∀ l, U l}
    (holds : ∀ i, R.Holds M (possPa P) σ u i) : Consistent R (diagPa M.diag) σ := by
  intro i j hv hpar
  rw [← R.holds_eq (holds i), ← R.holds_eq (holds j)]
  refine Past.sigma_resp_congr M (pa_subset_possPa hP M hc) (self_notMem_possPa hP) hv
    (fun t ht => hpar t ?_) u
  simp only [diagPa, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (M.diag_dir).mpr ht

section Model

variable [∀ t, Fintype (X t)] [∀ t, DecidableEq (X t)]

/-- The parents of `i` in `G`. -/
abbrev PaT (G : ADMG n) (i : Fin n) : Type := {j : Fin n // G.dir j i = true}

/-- The exogenous roots of the random-function model: a function of the parents for every
vertex and a unit root for every pair. -/
def RootU (G : ADMG n) (X : Fin n → Type) : Roots n → Type
  | .inl i => ((j : PaT G i) → X j.1) → X i
  | .inr _ => Unit

instance RootU.fintype (G : ADMG n) : ∀ l, Fintype (RootU G X l)
  | .inl i => show Fintype (((j : PaT G i) → X j.1) → X i) from inferInstance
  | .inr _ => show Fintype Unit from inferInstance

instance RootU.nonempty (G : ADMG n) : ∀ l, Nonempty (RootU G X l)
  | .inl i => ⟨show ((j : PaT G i) → X j.1) → X i from fun _ => default⟩
  | .inr _ => ⟨show Unit from ()⟩

/-- Vertex `i` applies the function drawn for it to the values of its parents in `G`. -/
def rfMech (G : ADMG n) (hG : G.WF) : Mech n X (Roots n) (RootU G X) :=
  Mech.ofADMG G hG (fun i x u => (u (.inl i) : ((j : PaT G i) → X j.1) → X i) fun j => x j.1)
    (fun i x x' u h =>
      congrArg (u (.inl i) : ((j : PaT G i) → X j.1) → X i) (funext fun j => h j.1 j.2))
    (fun i x u u' h => by
      have e : u (.inl i) = u' (.inl i) := h (.inl i) (Finset.mem_insert_self _ _)
      show (u (.inl i) : ((j : PaT G i) → X j.1) → X i) (fun j => x j.1) =
        (u' (.inl i) : ((j : PaT G i) → X j.1) → X i) (fun j => x j.1)
      rw [e])

/-- **The random-function SCM** on `G` (proof of Proposition 1 and Appendix B.2): every
function of the parents is drawn uniformly and independently. -/
noncomputable def rfSCM (G : ADMG n) (hG : G.WF) : SCM n X (Roots n) (RootU G X) :=
  { rfMech G hG with
    p := fun l _ => 1 / (Fintype.card (RootU G X l) : ℝ)
    p_nonneg := fun _ _ => le_of_lt (one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    p_sum := fun l => by
      have hc : (Fintype.card (RootU G X l) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_one_div_cancel hc }

theorem rf_prob_pos (G : ADMG n) (hG : G.WF) (u : ∀ l, RootU G X l) :
    0 < (rfSCM G hG).prob u := by
  unfold SCM.prob
  exact Finset.prod_pos fun l _ => by
    show 0 < 1 / (Fintype.card (RootU G X l) : ℝ)
    exact one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

theorem P_pos {L : Type} {U : L → Type} [Fintype L] [DecidableEq L] [∀ l, Fintype (U l)]
    (S : SCM n X L U) (hprob : ∀ u, 0 < S.prob u) (E : (∀ l, U l) → Prop) {u₀ : ∀ l, U l}
    (h : E u₀) : 0 < @SCM.P n X L U _ _ _ S E (Classical.decPred _) := by
  classical
  unfold SCM.P
  calc 0 < S.prob u₀ := hprob u₀
    _ = (if E u₀ then S.prob u₀ else 0) := (if_pos h).symm
    _ ≤ ∑ u, if E u then S.prob u else 0 :=
      Finset.single_le_sum (f := fun u => if E u then S.prob u else 0)
        (fun u _ => by split_ifs <;> simp [S.prob_nonneg u]) (Finset.mem_univ u₀)

theorem rf_diag (G : ADMG n) (hG : G.WF) : (rfSCM (X := X) G hG).toMech.diag = G := by
  show (rfMech (X := X) G hG).diag = G
  unfold rfMech
  exact Mech.ofADMG_diag _ _ _ _ _

theorem rf_compat (G : ADMG n) (hG : G.WF) (hmag : MEC M0 G.mag) :
    (rfSCM (X := X) G hG).toMech.CompatPAG M0 := by
  show MEC M0 (rfSCM (X := X) G hG).toMech.diag.mag
  rw [rf_diag]
  exact hmag

/-- The exogenous value where every function is constant at `v`. -/
def constRoot (G : ADMG n) (v : ∀ i, X i) : ∀ l, RootU G X l
  | .inl i => show ((j : PaT G i) → X j.1) → X i from fun _ => v i
  | .inr _ => show Unit from ()

/-- The random-function SCM has a positive observational distribution. -/
theorem rf_observational_pos (G : ADMG n) (hG : G.WF) (v : ∀ i, X i) :
    0 < @SCM.P n X (Roots n) (RootU G X) _ _ _ (rfSCM G hG)
      (fun u => (rfSCM G hG).toMech.resp ∅ v u = v) (Classical.decPred _) := by
  refine P_pos _ (rf_prob_pos G hG) _ (u₀ := constRoot G v) ?_
  symm
  apply Mech.eq_resp
  intro i
  rw [if_neg (Finset.notMem_empty i)]
  rfl

/-- The certified function of `w`: the certified value at every certified parent assignment. -/
noncomputable def certFun (R : Past X m) (G : ADMG n) (σ : R.Assignment) (w : Fin n)
    (a : (j : PaT G w) → X j.1) : X w := by
  classical
  exact if h : ∃ i, R.var i = w ∧ ∀ j : PaT G w, R.parents σ i j.1 = a j then
    extract w ⟨R.var (Classical.choose h), σ (Classical.choose h)⟩ else default

/-- The exogenous value where every function is the certified one. -/
noncomputable def certRoot (R : Past X m) (G : ADMG n) (σ : R.Assignment) :
    ∀ l, RootU G X l
  | .inl w => certFun R G σ w
  | .inr _ => show Unit from ()

theorem holds_certRoot (hP : IsPAG P M0) {R : Past X m} {G : ADMG n} (hG : G.WF)
    (hmag : MEC M0 G.mag) {σ : R.Assignment} (cons : Consistent R (diagPa G) σ) (i : Fin m) :
    R.Holds (rfSCM G hG).toMech (possPa P) σ (certRoot R G σ) i := by
  have hc := rf_compat (X := X) G hG hmag
  unfold Past.Holds
  rw [Mech.resp_of_pa_subset (self_notMem_possPa hP _) (pa_subset_possPa hP _ hc _)]
  show certFun R G σ (R.var i) (fun j => R.parents σ i j.1) = σ i
  unfold certFun
  split_ifs with h
  · obtain ⟨hv, hpar⟩ := Classical.choose_spec h
    have e := cons _ i hv fun t ht => hpar ⟨t, by
      rw [← hv]
      simpa [diagPa] using ht⟩
    rw [e, extract_mk]
  · exact (h ⟨i, rfl, fun _ => rfl⟩).elim

end Model

/-- `P(y⋆)` in the SCM `S` through the PAST equalities (Eq. `eq: past result2`). -/
noncomputable def pastSum [∀ t, Fintype (X t)] [∀ t, DecidableEq (X t)] (R : Past X m)
    (P : PMG n) {L : Type} {U : L → Type} [Fintype L] [DecidableEq L] [∀ l, Fintype (U l)]
    (S : SCM n X L U) : ℝ :=
  ∑ σ : R.Assignment, @SCM.P n X L U _ _ _ S
    (fun u => R.Admissible σ ∧ ∀ i, R.Holds S.toMech (possPa P) σ u i) (Classical.decPred _)

section Sum

variable [∀ t, Fintype (X t)] [∀ t, DecidableEq (X t)]

/-- A consistent assignment for a diagram whose induced MAG is in the class gives `P(y⋆) > 0` in
the random-function SCM, which is compatible and has a positive observational distribution
(`rf_compat`, `rf_observational_pos`). -/
theorem rf_pastSum_pos (hP : IsPAG P M0) {R : Past X m} {G : ADMG n} (hG : G.WF)
    (hmag : MEC M0 G.mag) {σ : R.Assignment} (adm : R.Admissible σ)
    (cons : Consistent R (diagPa G) σ) : 0 < pastSum R P (rfSCM G hG) := by
  classical
  unfold pastSum
  have term := P_pos (rfSCM G hG) (rf_prob_pos G hG)
    (fun u => R.Admissible σ ∧ ∀ i, R.Holds (rfSCM G hG).toMech (possPa P) σ u i)
    (u₀ := certRoot R G σ) ⟨adm, holds_certRoot hP hG hmag cons⟩
  refine lt_of_lt_of_le term (Finset.single_le_sum (f := fun σ' => @SCM.P n X _ _ _ _ _
    (rfSCM G hG) (fun u => R.Admissible σ' ∧ ∀ i, R.Holds (rfSCM G hG).toMech (possPa P) σ' u i)
    (Classical.decPred _)) (fun σ' _ => ?_) (Finset.mem_univ σ))
  unfold SCM.P
  exact Finset.sum_nonneg fun u _ => by split_ifs <;> simp [SCM.prob_nonneg]

theorem exists_of_pastSum_ne_zero {R : Past X m} {L : Type} {U : L → Type} [Fintype L]
    [DecidableEq L] [∀ l, Fintype (U l)] {S : SCM n X L U} (h : pastSum R P S ≠ 0) :
    ∃ σ u, R.Admissible σ ∧ ∀ i, R.Holds S.toMech (possPa P) σ u i := by
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  unfold SCM.P at hσ
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ
  by_cases e : R.Admissible σ ∧ ∀ i, R.Holds S.toMech (possPa P) σ u i
  · exact ⟨σ, u, e⟩
  · exact (hu (if_neg e)).elim

end Sum

/-! ## Lemma 3 and Proposition 1 -/

/-- Variables with more than one counterfactual in `𝐖⋆` (the set `𝐑`). -/
def Repeated (R : Past X m) (w : Fin n) : Prop := ∃ i j, i ≠ j ∧ R.var i = w ∧ R.var j = w

/-- **Lemma 3** (`lem:zero-parent-assignment`).  Let `Q` be a terminal PMG (no circle mark at a
repeated variable) that completes its arrows (Lemma 16.1 of Wang, Qin and Zhou).  Some MAG `M`
of the class in `[Q]` preserves every distinction between parent assignments: for responses
`i ≠ j` of one variable, assignments that differ on the possible parents in `Q` differ on the
parents in `M`. -/
theorem lemma3 {R : Past X m} {Q : PMG n} (hQ : CompletesArrows Q M0)
    (terminal : ∀ w, Repeated R w → ∀ x, Q.m x w ≠ some .circle) :
    ∃ M, MEC M0 M ∧ Agrees Q M ∧ ∀ (p q : ∀ t, X t) (i j : Fin m), i ≠ j → R.var i = R.var j →
      (∃ t, Q.possDir t (R.var i) = true ∧ p t ≠ q t) →
        ∃ t, M.dir t (R.var i) = true ∧ p t ≠ q t := by
  obtain ⟨M, hM, agree, par⟩ := exists_parents_eq hQ
  refine ⟨M, hM, agree, fun p q i j hij hv ⟨t, ht, hne⟩ => ⟨t, ?_, hne⟩⟩
  exact (par (R.var i) (terminal _ ⟨i, j, hij, rfl, hv.symm⟩) t).mpr ht

/-- **Lemma 3 for a PAG** without circle marks at the repeated variables (`zero` stops at `P`):
unconditional, through the standard completion of the CTF layer. -/
theorem lemma3_pag {R : Past X m} (hP : IsPAG P M0)
    (terminal : ∀ w, Repeated R w → ∀ x, P.m x w ≠ some .circle) :
    ∃ M, MEC M0 M ∧ Agrees P M ∧ ∀ (p q : ∀ t, X t) (i j : Fin m), i ≠ j → R.var i = R.var j →
      (∃ t, P.possDir t (R.var i) = true ∧ p t ≠ q t) →
        ∃ t, M.dir t (R.var i) = true ∧ p t ≠ q t :=
  lemma3 (pag_completes_arrows hP) terminal

/-- The terminal PMGs `T` of a search of `zero` and the properties of Wang, Qin and Zhou (2023)
used by the proof of Proposition 1. -/
structure Search (R : Past X m) (M0 : ADMG n) (T : PMG n → Prop) : Prop where
  /-- A terminal PMG has no circle mark at a repeated variable. -/
  terminal : ∀ Q, T Q → ∀ w, Repeated R w → ∀ x, Q.m x w ≠ some .circle
  /-- Every MAG of the class lies in `[Q]` for some terminal `Q` (Theorem 3 and soundness of the
  orientation rules: the branch following the MAG is accepted). -/
  cover : ∀ M, MEC M0 M → ∃ Q, T Q ∧ Agrees Q M
  /-- Every terminal `Q` completes its arrows (Lemma 16.1). -/
  complete : ∀ Q, T Q → CompletesArrows Q M0

section Prop1

variable {R : Past X m} (hW : R.WellFormed) {T : PMG n → Prop} (search : Search R M0 T)
  (fresh : (w : Fin n) → Fin m → X w) (hinj : ∀ w, Function.Injective (fresh w))
  (hnew : ∀ w l, ¬ Mentions R ⟨w, fresh w l⟩)
include hW search hinj hnew

/-- Some terminal branch of `zero` has no conflict exactly when some diagram whose induced MAG is
in the class admits a consistent assignment (the certificate of Appendix B.2). -/
theorem zero_iff_certificate :
    (∃ Q, T Q ∧ ¬ ForcedConflict R (possPa Q)) ↔
      ∃ G : ADMG n, G.WF ∧ MEC M0 G.mag ∧ ∃ σ, R.Admissible σ ∧ Consistent R (diagPa G) σ := by
  constructor
  · rintro ⟨Q, hT, noConf⟩
    obtain ⟨M, hM, agree, par⟩ := exists_parents_eq (search.complete Q hT)
    obtain ⟨σ, adm, cons⟩ := (not_conflict_iff hW (possPa Q) fresh hinj hnew).mp noConf
    refine ⟨M, hM.1.wf, by rw [ADMG.mag_self hM.1]; exact hM, σ, adm, ?_⟩
    intro i j hv hpar
    by_cases hij : i = j
    · subst hij
      rfl
    · have noCircle := search.terminal Q hT (R.var i) ⟨i, j, hij, rfl, hv.symm⟩
      refine cons i j hv fun t ht => hpar t ?_
      simp only [possPa, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [diagPa, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (par _ noCircle t).mpr ht
  · rintro ⟨G, hG, hmag, σ, adm, cons⟩
    obtain ⟨Q, hT, agree⟩ := search.cover G.mag hmag
    refine ⟨Q, hT, not_conflict_of_consistent adm (cons.mono fun w => ?_)⟩
    intro t ht
    simp only [diagPa, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [possPa, Finset.mem_filter, Finset.mem_univ, true_and]
    exact possDir_of_dir hmag.1 agree (ADMG.mag_dir_of_dir hG ht)

/-- **Proposition 1** (`prop: zero`).  For every search of `zero` with the properties of Wang,
Qin and Zhou (`Search`), and domains with `m` values the query does not mention, `zero` returns
`True` (every terminal branch has a conflict) exactly when `P(y⋆) = 0` in every compatible
SCM. -/
theorem prop1 [∀ t, Fintype (X t)] [∀ t, DecidableEq (X t)] (hP : IsPAG P M0) :
    (∀ Q, T Q → ForcedConflict R (possPa Q)) ↔
      ∀ (L : Type) (U : L → Type) [Fintype L] [DecidableEq L] [∀ l, Fintype (U l)]
        (S : SCM n X L U), S.toMech.CompatPAG M0 → pastSum R P S = 0 := by
  constructor
  · intro allConf L U _ _ _ S hc
    by_contra hne
    obtain ⟨σ, u, adm, holds⟩ := exists_of_pastSum_ne_zero hne
    obtain ⟨Q, hT, noConf⟩ := (zero_iff_certificate hW search fresh hinj hnew).mpr
      ⟨S.toMech.diag, S.toMech.diag_wf, hc, σ, adm, consistent_of_holds hP S.toMech hc holds⟩
    exact noConf (allConf Q hT)
  · intro allZero Q hT
    by_contra noConf
    obtain ⟨G, hG, hmag, σ, adm, cons⟩ :=
      (zero_iff_certificate hW search fresh hinj hnew).mp ⟨Q, hT, noConf⟩
    exact absurd (allZero (Roots n) (RootU G X) (rfSCM G hG) (rf_compat G hG hmag))
      (ne_of_gt (rf_pastSum_pos hP hG hmag adm cons))

end Prop1

/-! ## Unconditional instances -/

/-- The search that enumerates the MAGs of the class, each read as a PMG without circles. -/
def MagFamily (M0 : ADMG n) (Q : PMG n) : Prop := ∃ M, MEC M0 M ∧ Q = M.toPMG

theorem magFamily_search (R : Past X m) (M0 : ADMG n) : Search R M0 (MagFamily M0) where
  terminal Q hQ _ _ x := by
    obtain ⟨M, _, rfl⟩ := hQ
    exact markAt_ne_circle M x _
  cover M hM := ⟨M.toPMG, ⟨M, hM, rfl⟩, agrees_toPMG M⟩
  complete Q hQ := by
    obtain ⟨M, hM, rfl⟩ := hQ
    exact toPMG_completes_arrows hM

/-- The possible parents of a MAG read as a PMG are its parents. -/
theorem possPa_toPMG {M : ADMG n} (hM : M.IsMAG) (w : Fin n) : possPa M.toPMG w = diagPa M w := by
  ext x
  simp only [possPa, diagPa, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (dir_iff_possDir hM (agrees_toPMG M) (fun _ _ _ h => absurd h (markAt_ne_circle M _ _))
    (fun x => markAt_ne_circle M x w) x).symm

/-- **Proposition 1 by enumeration of the MAGs of the class** (unconditional): `P(y⋆) = 0` in
every compatible SCM exactly when, for every MAG `M` of the class, the equality closure with the
parents in `M` has a conflict. -/
theorem prop1_mags [∀ t, Fintype (X t)] [∀ t, DecidableEq (X t)] {R : Past X m}
    (hW : R.WellFormed) (hP : IsPAG P M0) (fresh : (w : Fin n) → Fin m → X w)
    (hinj : ∀ w, Function.Injective (fresh w)) (hnew : ∀ w l, ¬ Mentions R ⟨w, fresh w l⟩) :
    (∀ M, MEC M0 M → ForcedConflict R (diagPa M)) ↔
      ∀ (L : Type) (U : L → Type) [Fintype L] [DecidableEq L] [∀ l, Fintype (U l)]
        (S : SCM n X L U), S.toMech.CompatPAG M0 → pastSum R P S = 0 := by
  rw [← prop1 hW (magFamily_search R M0) fresh hinj hnew hP]
  constructor
  · rintro h Q ⟨M, hM, rfl⟩
    have e : possPa M.toPMG = diagPa M := funext (possPa_toPMG hM.1)
    rw [e]
    exact h M hM
  · intro h M hM
    have e : possPa M.toPMG = diagPa M := funext (possPa_toPMG hM.1)
    rw [← e]
    exact h _ ⟨M, hM, rfl⟩

/-- The search that stops at the PAG, when the PAG has no circle mark at a repeated variable. -/
theorem pag_search {R : Past X m} (hP : IsPAG P M0)
    (noCircle : ∀ w, Repeated R w → ∀ x, P.m x w ≠ some .circle) : Search R M0 (· = P) where
  terminal Q hQ w hw x := by
    subst hQ
    exact noCircle w hw x
  cover M hM := ⟨P, rfl, agrees_of_mec hP hM⟩
  complete Q hQ := by
    subst hQ
    exact pag_completes_arrows hP

/-- **Proposition 1 when `zero` stops at the PAG** (no circle mark at a repeated variable;
unconditional): `P(y⋆) = 0` in every compatible SCM exactly when the equality closure with the
possible parents in `P` has a conflict. -/
theorem prop1_pag [∀ t, Fintype (X t)] [∀ t, DecidableEq (X t)] {R : Past X m}
    (hW : R.WellFormed) (hP : IsPAG P M0)
    (noCircle : ∀ w, Repeated R w → ∀ x, P.m x w ≠ some .circle)
    (fresh : (w : Fin n) → Fin m → X w) (hinj : ∀ w, Function.Injective (fresh w))
    (hnew : ∀ w l, ¬ Mentions R ⟨w, fresh w l⟩) :
    ForcedConflict R (possPa P) ↔
      ∀ (L : Type) (U : L → Type) [Fintype L] [DecidableEq L] [∀ l, Fintype (U l)]
        (S : SCM n X L U), S.toMech.CompatPAG M0 → pastSum R P S = 0 := by
  rw [← prop1 hW (pag_search hP noCircle) fresh hinj hnew hP]
  exact ⟨fun h Q hQ => by subst hQ; exact h, fun h => h P rfl⟩

/-! ## Satisfiability of the hypotheses -/

/-- One counterfactual of `Fig2.A` with every parent intervention at `false`, on Boolean domains. -/
def witnessPast : Past (fun _ : Fin 4 => Bool) 1 :=
  ⟨fun _ => 0, fun _ => none, fun _ t => .spec ⟨t, false⟩⟩

/-- The hypotheses of `prop1_mags` and `prop1` hold together: a PAG of Figure 2, a well-formed
PAST representation, the MAG enumeration and a fresh value (`true`) per domain. -/
theorem prop1_witness :
    IsPAG Fig2.P Fig2.M2 ∧ witnessPast.WellFormed ∧ Search witnessPast Fig2.M2 (MagFamily Fig2.M2) ∧
      (∀ _w : Fin 4, Function.Injective (fun _ : Fin 1 => true : Fin 1 → Bool)) ∧
      ∀ (w : Fin 4) (l : Fin 1), ¬ Mentions witnessPast ⟨w, true⟩ := by
  refine ⟨Fig2.isPAG, fun _ _ => rfl, magFamily_search _ _, fun _ a b _ => Subsingleton.elim a b,
    fun w l h => ?_⟩
  rcases h with ⟨k, e⟩ | ⟨i, t, e⟩
  · have r : witnessPast.resp k = .idx k := rfl
    rw [r] at e
    cases e
  · injection e with e
    exact Bool.noConfusion (eq_of_heq (Sigma.mk.inj e).2)

end Mec.CtfMec.Zero
