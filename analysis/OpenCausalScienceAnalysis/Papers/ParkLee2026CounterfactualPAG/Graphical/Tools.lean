import MecLean.Common.Model

set_option linter.unusedSectionVars false

/-!
# Counterfactual Identification under Markov Equivalence (graphical approach): Section 3.1

Source: Overleaf folder `(ICML) Counterfactual Identification under Markov Equivalence -
Graphical Approach`, `main.tex` and `sections/03.Counterfactual_Identification.tex`.

Throughout, `P` is the PAG of the class of a MAG `M0` (`IsPAG P M0`) and the SCM is compatible
with it (`Mech.CompatPAG M0`: the induced MAG is in the class).  An unnested counterfactual
`W_t` is a vertex `w`, an intervened set `T` and values `t` (only `t` on `T` matters); at an
exogenous value `u` it takes the value `M.resp T t u w`.

* `minSet P S y` is the set `Z` of Lemma 1: the vertices of `S` with a possibly directed path to
  `y` whose later vertices avoid `S`.
* `minimization` is Lemma 1; `ancestral_closure` is Eq. `eq: ancestral closure`; `past` is Lemma 2 (PAST);
  `past_zero` is the constraint behind Eq. `eq: PAST zero form`; `interventional_eq_factual` gives the positivity
  bound `Q[A](v) ≥ P(v)` used in the proof of Theorem 1 (`thm: identification of a counterfactual factor`); `consistency` is tool ⑤(i).
-/

open Finset

namespace Mec.CtfMec

open Mec

variable {n : ℕ}

/-! ## Lemma 1: minimization over a PAG -/

/-- The retained interventions of Lemma 1. -/
def minSet (P : PMG n) (S : Finset (Fin n)) (y : Fin n) : Finset (Fin n) :=
  S.filter (fun z => P.PossAnc S z y)

theorem minSet_subset (P : PMG n) (S : Finset (Fin n)) (y : Fin n) : minSet P S y ⊆ S :=
  Finset.filter_subset _ _

theorem mem_minSet {P : PMG n} {S : Finset (Fin n)} {y z : Fin n} :
    z ∈ minSet P S y ↔ z ∈ S ∧ P.PossAnc S z y := by
  simp [minSet]

/-- **Lemma 1.**  In every SCM compatible with `P`, `Y_x = Y_{x ∩ Z}`. -/
theorem minimization {P : PMG n} {M0 : ADMG n} (hP : IsPAG P M0) {X : Fin n → Type}
    {L : Type} {U : L → Type} [DecidableEq L] [∀ i, Inhabited (X i)] (M : Mech n X L U)
    (hc : M.CompatPAG M0) {S : Finset (Fin n)} {y : Fin n} (x : ∀ i, X i) (u : ∀ l, U l) :
    M.resp S x u y = M.resp (minSet P S y) x u y := by
  apply Mech.resp_restrict (minSet_subset P S y) x u
  intro d hdS hdZ hpath
  rcases Reach.split_last S hpath with h | ⟨c, hcS, hcZ, h⟩
  · -- the path from `d` avoids `S`: `d ∈ Z`
    have hS : minSet P S y ∪ S = S := Finset.union_eq_right.mpr (minSet_subset P S y)
    rw [hS] at h
    exact hdZ (mem_minSet.mpr ⟨hdS, M.possAnc_of_ancAvoid hP hc h⟩)
  · have hS : minSet P S y ∪ S = S := Finset.union_eq_right.mpr (minSet_subset P S y)
    rw [hS] at h
    exact hcZ (mem_minSet.mpr ⟨hcS, M.possAnc_of_ancAvoid hP hc h⟩)

/-! ## Eq. `eq: ancestral closure` -/

/-- **Eq. `eq: ancestral closure`.**  Let `w ∈ A = PossAn(y)_{P \ S}` and let `Z = minSet P S w` be the
interventions retained by `‖W_x‖`.  A possible parent `t ∉ Z` of `w` lies in `A`, and
normalizing `T_z` gives the same counterfactual as normalizing `T_x`. -/
theorem ancestral_closure {P : PMG n} {S : Finset (Fin n)} {y w t : Fin n}
    (hw : w ∉ S ∧ P.PossAnc S w y) (ht : P.possDir t w = true) (htZ : t ∉ minSet P S w) :
    (t ∉ S ∧ P.PossAnc S t y) ∧ minSet P S t ⊆ minSet P S w ∧
      minSet P (minSet P S w) t = minSet P S t := by
  have htS : t ∉ S := fun h => htZ (mem_minSet.mpr ⟨h, Reach.single ht hw.1⟩)
  have hsub : minSet P S t ⊆ minSet P S w := by
    intro z hz
    obtain ⟨hzS, hzt⟩ := mem_minSet.mp hz
    exact mem_minSet.mpr ⟨hzS, Reach.tail hzt ht hw.1⟩
  refine ⟨⟨htS, Reach.head ht hw.1 hw.2⟩, hsub, ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨hzZ, hzt⟩ := mem_minSet.mp hz
    have hzS : z ∈ S := minSet_subset P S w hzZ
    rcases Reach.split_last S hzt with h | ⟨c, hcS, hcZ, h⟩
    · have hU : minSet P S w ∪ S = S := Finset.union_eq_right.mpr (minSet_subset P S w)
      rw [hU] at h
      exact mem_minSet.mpr ⟨hzS, h⟩
    · have hU : minSet P S w ∪ S = S := Finset.union_eq_right.mpr (minSet_subset P S w)
      rw [hU] at h
      exact absurd (hsub (mem_minSet.mpr ⟨hcS, h⟩)) hcZ
  · intro hz
    obtain ⟨hzS, hzt⟩ := mem_minSet.mp hz
    exact mem_minSet.mpr ⟨hsub hz, Reach.mono_avoid (minSet_subset P S w) hzt⟩

/-! ## Lemma 2 (PAST) -/

section PAST

variable {P : PMG n} {M0 : ADMG n} {X : Fin n → Type} {L : Type} {U : L → Type}
  [DecidableEq L] [∀ i, Inhabited (X i)]

/-- The possible parents of `v` in `P`. -/
def possPa (P : PMG n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun t => P.possDir t v = true)

theorem self_notMem_possPa (hP : IsPAG P M0) (a : Fin n) : a ∉ possPa P a := by
  simp [possPa, hP.possDir_self a]

/-- In a compatible SCM every listed endogenous argument is a possible parent. -/
theorem pa_subset_possPa (hP : IsPAG P M0) (M : Mech n X L U) (hc : M.CompatPAG M0)
    (a : Fin n) : M.pa a ⊆ possPa P a := by
  intro i hi
  simp only [possPa, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Mech.possDir_of_mem_pa hP hc hi

/-- One step of PAST: the atom `k` agrees with its parent-fixed form as soon as every atom
`j k i` attached to an actual parent `i ∉ T k` of `v k` holds. -/
theorem past_step (hP : IsPAG P M0) (M : Mech n X L U) (hc : M.CompatPAG M0) {K : Type}
    (v : K → Fin n) (T : K → Finset (Fin n)) (t w p : K → ∀ i, X i) (j : K → Fin n → K)
    (k : K) (hv : v k ∉ T k)
    (hj : ∀ t', P.possDir t' (v k) = true → t' ∉ T k →
      v (j k t') = t' ∧ T (j k t') = minSet P (T k) t' ∧ ∀ i ∈ T (j k t'), t (j k t') i = t k i)
    (hp₁ : ∀ i ∈ T k, p k i = t k i)
    (hp₂ : ∀ t', P.possDir t' (v k) = true → t' ∉ T k → p k t' = w (j k t') t')
    (u : ∀ l, U l)
    (hih : ∀ i ∈ M.pa (v k), i ∉ T k →
      M.resp (T (j k i)) (t (j k i)) u (v (j k i)) = w (j k i) (v (j k i))) :
    M.resp (T k) (t k) u (v k) = M.resp (possPa P (v k)) (p k) u (v k) := by
  rw [Mech.resp_of_pa_subset (self_notMem_possPa hP (v k)) (pa_subset_possPa hP M hc (v k)),
    Mech.resp_of_not_mem hv]
  apply M.f_pa
  intro i hi
  by_cases hiT : i ∈ T k
  · rw [Mech.resp_of_mem hiT, hp₁ i hiT]
  · have hpd : P.possDir i (v k) = true := Mech.possDir_of_mem_pa hP hc hi
    obtain ⟨hvj, hTj, htj⟩ := hj i hpd hiT
    have h1 := hih i hi hiT
    rw [hvj] at h1
    have hcongr : M.resp (T (j k i)) (t k) u = M.resp (T (j k i)) (t (j k i)) u :=
      Mech.resp_congr u (fun i' hi' => (htj i' hi').symm)
    rw [hp₂ i hpd hiT, ← h1, minimization hP M hc (S := T k) (y := i) (t k) u, ← hTj, hcongr]

/-- **Lemma 2 (PAST).**  Atoms `k` are normalized counterfactuals `(v k)_{t k}` with values
`w k (v k)`.  Closure (Eq. `eq: ancestral closure`): for a possible parent `t' ∉ T k` of `v k`, the atom
`j k t'` is `‖t'_{t k}‖`.  The parent assignment `p k` agrees with `t k` on `T k` and supplies
the value of `j k t'` at every other possible parent.  Then the two conjunctions hold at the same
exogenous values. -/
theorem past (hP : IsPAG P M0) (M : Mech n X L U) (hc : M.CompatPAG M0) {K : Type}
    (v : K → Fin n) (T : K → Finset (Fin n)) (t w p : K → ∀ i, X i) (j : K → Fin n → K)
    (hv : ∀ k, v k ∉ T k)
    (hj : ∀ k t', P.possDir t' (v k) = true → t' ∉ T k →
      v (j k t') = t' ∧ T (j k t') = minSet P (T k) t' ∧ ∀ i ∈ T (j k t'), t (j k t') i = t k i)
    (hp₁ : ∀ k, ∀ i ∈ T k, p k i = t k i)
    (hp₂ : ∀ k t', P.possDir t' (v k) = true → t' ∉ T k → p k t' = w (j k t') t')
    (u : ∀ l, U l) :
    (∀ k, M.resp (T k) (t k) u (v k) = w k (v k)) ↔
      (∀ k, M.resp (possPa P (v k)) (p k) u (v k) = w k (v k)) := by
  constructor
  · intro h k
    exact (past_step hP M hc v T t w p j k (hv k) (hj k) (hp₁ k) (hp₂ k) u
      (fun i _ _ => h (j k i))).symm.trans (h k)
  · intro h
    have key : ∀ a, ∀ k, v k = a → M.resp (T k) (t k) u (v k) = w k (v k) := by
      intro a
      refine rank_induction M.rank
        (P := fun a => ∀ k, v k = a → M.resp (T k) (t k) u (v k) = w k (v k))
        (fun a ih => ?_) a
      intro k hk
      have hih : ∀ i ∈ M.pa (v k), i ∉ T k →
          M.resp (T (j k i)) (t (j k i)) u (v (j k i)) = w (j k i) (v (j k i)) := by
        intro i hi hiT
        obtain ⟨hvj, -, -⟩ := hj k i (Mech.possDir_of_mem_pa hP hc hi) hiT
        have hlt : M.rank i < M.rank a := by
          rw [← hk]
          exact M.pa_rank hi
        exact ih i hlt (j k i) hvj
      exact (past_step hP M hc v T t w p j k (hv k) (hj k) (hp₁ k) (hp₂ k) u hih).trans (h k)
    exact fun k => key (v k) k rfl

/-- **Eq. `eq: PAST zero form`.**  Two atoms of one variable whose parent assignments agree on the actual
parents cannot take different values at the same exogenous value. -/
theorem past_zero (hP : IsPAG P M0) (M : Mech n X L U) (hc : M.CompatPAG M0) {a : Fin n}
    {w₁ w₂ : X a} (pa₁ pa₂ : ∀ i, X i) (h : ∀ i ∈ M.pa a, pa₁ i = pa₂ i) (u : ∀ l, U l)
    (h₁ : M.resp (possPa P a) pa₁ u a = w₁) (h₂ : M.resp (possPa P a) pa₂ u a = w₂) :
    w₁ = w₂ := by
  rw [← h₁, ← h₂,
    Mech.resp_of_pa_subset (self_notMem_possPa hP a) (pa_subset_possPa hP M hc a),
    Mech.resp_of_pa_subset (self_notMem_possPa hP a) (pa_subset_possPa hP M hc a)]
  exact M.f_pa a pa₁ pa₂ u h

end PAST

/-! ## Auxiliary facts used by the tools and by Theorem 1 -/

section Aux

variable {X : Fin n → Type} {L : Type} {U : L → Type} [DecidableEq L] [∀ i, Inhabited (X i)]

/-- Intervening on any set at the factual values reproduces the factual values; hence
`Q[A](v) = P(v ∩ A | do(v \ A)) ≥ P(v)` (proof of Theorem 1). -/
theorem interventional_eq_factual (M : Mech n X L U) (S : Finset (Fin n)) (v : ∀ i, X i)
    (u : ∀ l, U l) (hv : M.resp ∅ v u = v) : M.resp S v u = v := by
  rw [Mech.resp_extend (M := M) (Finset.empty_subset S) v v u (fun _ _ => rfl)
    (fun i _ _ => (congrFun hv i).symm), hv]

/-- Tool ⑤(i), consistency: if `X_z = x` then `Y_{z x} = Y_z`. -/
theorem consistency (M : Mech n X L U) {Z : Finset (Fin n)} {xv : Fin n} (hx : xv ∉ Z)
    (z : ∀ i, X i) (val : X xv) (u : ∀ l, U l) (h : M.resp Z z u xv = val) :
    M.resp (insert xv Z) (Function.update z xv val) u = M.resp Z z u := by
  refine Mech.resp_extend (Finset.subset_insert xv Z) z (Function.update z xv val) u ?_ ?_
  · intro i hi
    have hne : i ≠ xv := by
      rintro rfl
      exact hx hi
    exact Function.update_of_ne hne val z
  · intro i hi hiZ
    have hieq : i = xv := by
      rcases Finset.mem_insert.mp hi with e | e
      · exact e
      · exact absurd e hiZ
    subst hieq
    rw [h]
    exact Function.update_self _ _ _

end Aux

end Mec.CtfMec
