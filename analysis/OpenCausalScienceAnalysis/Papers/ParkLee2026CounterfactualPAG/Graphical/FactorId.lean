import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.Districts
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.Buckets
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.Zero
import OpenCausalScienceAnalysis.Identification.QFactor

set_option linter.unusedSectionVars false

/-!
# Theorem 1, the "if" direction: identification of a counterfactual factor

Source: `sections/03.Counterfactual_Identification.tex` (Theorem `thm: identification of a
counterfactual factor`, Eqs. `eq: bucket prefix sets`–`eq: counterfactual factor identification`)
and the proof of Theorem 1 in `sections/Appendix_Proofs.tex`, manuscript `40459ca`.

The ctf-factor `Q[T⋆](t)` retains one counterfactual `T_{[p_T]}` per vertex of `T`, intervening on
every possible parent of `T` in `P` (`ctfQ`).  The buckets of `T` are the level sets of an index
`β` (`bucket`), with prefixes `H^{<i}` (`pre`) and `J_i = pc(B_i)_{P[H^{<i+1}]}` (`Jset`).  The two
assignment checks are `Check1` (within each bucket, an intervention value on a possible parent
equals that parent's retained value) and `Check2` (Eq. `eq: prefix assignment agreement`).

* `ctf_comps` (Correa, Lee and Bareinboim 2021, Thm. 2, for parent-fixed counterfactuals): the
  ctf-factor of a set factorizes over the c-components of `G[H]`; the events of one component read
  only its exogenous roots (public `SCM.P_forall_indep`).
* `ctf_eq_fix` (Raghavan et al. 2026, Lemma B.7): when the retained values and the intervention
  values on the actual parents agree with `v`, the ctf-factor of a set is its c-factor at `v`.
* `step`: one bucket's ratio, `Q[H⋆^{≤i}] = Q[H⋆^{≤i-1}] · Q[H^{≤i}](v^i) / Q[H^{≤i-1}](v^i)`, for
  a positive observational distribution and agreement on the c-components meeting the bucket.
* `agree`: the assignment checks give that agreement.  A c-component meeting `B_i` lies in `J_i`
  by **Lemma 4** (`cc_subset_pc`); a parent in an earlier bucket's circle component is in `J_i` by
  **Lemma 7 (3)** of the appendix, taken here as the graphical hypothesis `Lemma73` (not
  formalized: its proof uses Jaber et al. 2018, Lemma 14, Jaber et al. 2022, Lemmas 6–7, the
  visibility criterion and the characterization of Markov equivalence).
* `thm1_if` (**Theorem 1, "if"**): `Q[T⋆](t) = ∏_i Q[H^{≤i}](v^i) / Q[H^{≤i-1}](v^i)` in every
  compatible SCM with a positive observational distribution; `thm1_if_marg`: the same with each
  c-factor written as a marginal of `Q[T]` (Tian 2004, Lemma 3, public `SCM.Q_marg_ancestral`;
  the prefixes are ancestral by `Buckets.anc_forward`), i.e. an identifying expression whenever
  `Q[T]` is identified.
* `lemma73_of_injective`, `thm1_if_singleton`: with singleton buckets Lemma 7 (3) holds, so the
  theorem is unconditional there.
-/

open Finset

namespace Mec.CtfMec.FactorId

open Mec Mec.QFac Mec.PMGVis

variable {n : ℕ} {X : Fin n → Type} [∀ i, Fintype (X i)] [∀ i, Inhabited (X i)]
  [∀ i, DecidableEq (X i)] {L : Type} {U : L → Type} [Fintype L] [DecidableEq L]
  [∀ l, Fintype (U l)]

/-! ## Counterfactual factors -/

/-- The ctf-factor `Q[A⋆](t)`: every retained counterfactual `T_{[p T]}`, `T ∈ A`, takes the
value `t T`. -/
noncomputable def ctfQ (S : SCM n X L U) (P : PMG n) (p : Fin n → ∀ i, X i) (t : ∀ i, X i)
    (A : Finset (Fin n)) : ℝ :=
  @SCM.P n X L U _ _ _ S (fun u => ∀ j ∈ A, S.toMech.resp (possPa P j) (p j) u j = t j)
    (Classical.decPred _)

/-- The probability that the equations of `A` return `t` at the arguments `p`. -/
noncomputable def fixP (S : SCM n X L U) (p : Fin n → ∀ i, X i) (t : ∀ i, X i)
    (A : Finset (Fin n)) : ℝ :=
  @SCM.P n X L U _ _ _ S (fun u => ∀ j ∈ A, S.toMech.f j (p j) u = t j) (Classical.decPred _)

variable {P : PMG n} {M0 : ADMG n}

theorem ctfQ_eq_fixP (hP : IsPAG P M0) (S : SCM n X L U) (hc : S.toMech.CompatPAG M0)
    (p : Fin n → ∀ i, X i) (t : ∀ i, X i) (A : Finset (Fin n)) :
    ctfQ S P p t A = fixP S p t A := by
  unfold ctfQ fixP
  apply SCM.P_congr_inst
  intro u
  apply forall₂_congr
  intro j _
  rw [Mech.resp_of_pa_subset (self_notMem_possPa hP j) (pa_subset_possPa hP S.toMech hc j)]

/-- The c-factor `Q[A](v)` is the probability that the equations of `A` return `v` at `v`. -/
theorem Q_eq_fixP (S : SCM n X L U) (A : Finset (Fin n)) (v : ∀ i, X i) :
    S.Q A v = fixP S (fun _ => v) v A :=
  (SCM.Q_eq_P_fix S A v).trans (SCM.P_congr_inst S _ _ fun _ => Iff.rfl)

/-- **Correa, Lee and Bareinboim (2021), Thm. 2, for parent-fixed counterfactuals.**  Over a set
`A ⊆ H`, the probability factorizes over the c-components of `G[H]`. -/
theorem fixP_comps (S : SCM n X L U) (p : Fin n → ∀ i, X i) (t : ∀ i, X i)
    {H A : Finset (Fin n)} (hA : A ⊆ H) :
    fixP S p t A = ∏ C ∈ S.toMech.diag.ccomps H, fixP S p t (A ∩ C) := by
  classical
  have hsym : ∀ i j, S.toMech.diag.bi i j = S.toMech.diag.bi j i := S.toMech.diag_wf.2.2.1
  unfold fixP
  have h1 : @SCM.P n X L U _ _ _ S (fun u => ∀ j ∈ A, S.toMech.f j (p j) u = t j)
      (Classical.decPred _) =
      @SCM.P n X L U _ _ _ S (fun u => ∀ C ∈ S.toMech.diag.ccomps H, ∀ j ∈ A ∩ C,
        S.toMech.f j (p j) u = t j) (Classical.decPred _) := by
    apply SCM.P_congr_inst
    intro u
    constructor
    · intro h C _ j hj
      exact h j (Finset.mem_inter.mp hj).1
    · intro h j hj
      exact h _ (ccOf_mem_ccomps (hA hj)) j (Finset.mem_inter.mpr ⟨hj, mem_ccOf_self H j⟩)
  rw [h1]
  refine (SCM.P_congr_inst S _ _ (fun u => Iff.rfl)).trans ((SCM.P_forall_indep S
    (S.toMech.diag.ccomps H) (fun C u => ∀ j ∈ A ∩ C, S.toMech.f j (p j) u = t j)
    (fun C => C.biUnion S.ex) ?_ ?_).trans
    (Finset.prod_congr rfl (fun C _ => SCM.P_congr_inst S _ _ (fun u => Iff.rfl))))
  · intro C hC C' hC' hne
    rw [Finset.disjoint_left]
    intro l hl hl'
    obtain ⟨i, hi, hli⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨j, hj, hlj⟩ := Finset.mem_biUnion.mp hl'
    by_cases hij : i = j
    · subst hij
      exact hne (ccomps_eq_of_mem hsym hC hC' hi hj)
    · have hbi : S.toMech.diag.bi i j = true := by
        apply decide_eq_true
        exact ⟨hij, ⟨l, Finset.mem_inter.mpr ⟨hli, hlj⟩⟩⟩
      have hjC : j ∈ C := mem_ccomp_of_bi hC hi (ccomps_subset hC' hj) hbi
      exact hne (ccomps_eq_of_mem hsym hC hC' hjC hj)
  · intro C _ u u' huu'
    apply forall₂_congr
    intro j hj
    rw [S.toMech.f_ex j (p j) u u'
      (fun l hl => huu' l (Finset.mem_biUnion.mpr ⟨j, (Finset.mem_inter.mp hj).2, hl⟩))]

/-- **Raghavan et al. (2026), Lemma B.7.**  If on `A` the retained values and the intervention
values on the actual parents agree with `v`, the ctf-factor of `A` is the c-factor `Q[A](v)`. -/
theorem fixP_eq_Q (S : SCM n X L U) {p : Fin n → ∀ i, X i} {t v : ∀ i, X i}
    {A : Finset (Fin n)} (agree : ∀ j ∈ A, t j = v j ∧ ∀ w ∈ S.pa j, p j w = v w) :
    fixP S p t A = S.Q A v := by
  rw [Q_eq_fixP]
  unfold fixP
  apply SCM.P_congr_inst
  intro u
  apply forall₂_congr
  intro j hj
  obtain ⟨ht, hp⟩ := agree j hj
  rw [S.toMech.f_pa j (p j) v u hp, ht]

/-! ## One bucket -/

/-- **One bucket's ratio** (proof of Theorem 1).  Let `B ⊆ H'` and suppose the retained values and
the intervention values on the actual parents agree with `v` on every c-component of `G[H']` that
meets `B`.  With a positive observational distribution,
`Q[H'⋆] = Q[(H' \ B)⋆] · Q[H'](v) / Q[H' \ B](v)`. -/
theorem step (S : SCM n X L U) (hpos : ∀ v, 0 < S.Q Finset.univ v) (p : Fin n → ∀ i, X i)
    (t v : ∀ i, X i) {H' B : Finset (Fin n)}
    (agree : ∀ C ∈ S.toMech.diag.ccomps H', (C ∩ B).Nonempty →
      ∀ j ∈ C, t j = v j ∧ ∀ w ∈ S.pa j, p j w = v w) :
    fixP S p t H' = fixP S p t (H' \ B) * (S.Q H' v / S.Q (H' \ B) v) := by
  rw [Q_eq_fixP, Q_eq_fixP, fixP_comps S p t (subset_refl H'),
    fixP_comps S p t (Finset.sdiff_subset (s := H') (t := B)),
    fixP_comps S (fun _ => v) v (subset_refl H'),
    fixP_comps S (fun _ => v) v (Finset.sdiff_subset (s := H') (t := B)),
    ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun C hC => ?_
  have hd : fixP S (fun _ => v) v ((H' \ B) ∩ C) ≠ 0 := by
    rw [← Q_eq_fixP]
    exact ne_of_gt (SCM.Q_pos_of_observational_pos S _ v (hpos v))
  by_cases hm : (C ∩ B).Nonempty
  · have ag := agree C hC hm
    have ha : fixP S p t (H' ∩ C) = fixP S (fun _ => v) v (H' ∩ C) := by
      rw [fixP_eq_Q (A := H' ∩ C) S (fun j hj => ag j (Finset.mem_inter.mp hj).2), Q_eq_fixP]
    have hb : fixP S p t ((H' \ B) ∩ C) = fixP S (fun _ => v) v ((H' \ B) ∩ C) := by
      rw [fixP_eq_Q (A := (H' \ B) ∩ C) S (fun j hj => ag j (Finset.mem_inter.mp hj).2),
        Q_eq_fixP]
    rw [ha, hb]
    field_simp
  · have e : (H' \ B) ∩ C = H' ∩ C := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun hB => hm ⟨w, Finset.mem_inter.mpr ⟨h2, hB⟩⟩⟩, h2⟩
    rw [e] at hd ⊢
    rw [div_self hd, mul_one]

/-! ## Buckets, prefixes and the assignment checks -/

/-- Bucket `i` of `T`. -/
def bucket (T : Finset (Fin n)) (β : Fin n → ℕ) (i : ℕ) : Finset (Fin n) :=
  T.filter fun w => β w = i

/-- The prefix of the buckets before `i` (`H^{≤ i-1}`). -/
def pre (T : Finset (Fin n)) (β : Fin n → ℕ) (i : ℕ) : Finset (Fin n) :=
  T.filter fun w => β w < i

/-- `J_i = pc(B_i)_{P[H^{≤ i}]}`, visibility evaluated in `P`. -/
def Jset (P : PMG n) (T : Finset (Fin n)) (β : Fin n → ℕ) (i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun w => ∃ r ∈ bucket T β i, PCRel P (pre T β (i + 1)) r w

theorem pre_succ_sdiff (T : Finset (Fin n)) (β : Fin n → ℕ) (i : ℕ) :
    pre T β (i + 1) \ bucket T β i = pre T β i := by
  ext w
  simp only [pre, bucket, Finset.mem_sdiff, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hT, h⟩, hn⟩
    have hne : β w ≠ i := fun e => hn ⟨hT, e⟩
    exact ⟨hT, by omega⟩
  · rintro ⟨hT, h⟩
    exact ⟨⟨hT, by omega⟩, fun ⟨_, e⟩ => by omega⟩

theorem bucket_subset_pre (T : Finset (Fin n)) (β : Fin n → ℕ) (i : ℕ) :
    bucket T β i ⊆ pre T β (i + 1) := by
  intro w hw
  simp only [pre, bucket, Finset.mem_filter] at hw ⊢
  exact ⟨hw.1, by omega⟩

/-- **First assignment check**: within a bucket, the intervention value on a possible parent is
that parent's retained value (Eq. `eq: circle input agreement`). -/
def Check1 (P : PMG n) (T : Finset (Fin n)) (β : Fin n → ℕ) (p : Fin n → ∀ i, X i)
    (t : ∀ i, X i) : Prop :=
  ∀ j ∈ T, ∀ x ∈ T, β x = β j → P.possDir x j = true → p j x = t x

/-- **Second assignment check** for the buckets below `k` (Eq. `eq: prefix assignment
agreement`): on `J_i`, the assignment `v^i` takes the retained values and the intervention
values on the possible parents outside the bucket. -/
def Check2 (P : PMG n) (T : Finset (Fin n)) (β : Fin n → ℕ) (p : Fin n → ∀ i, X i)
    (t : ∀ i, X i) (v : ℕ → ∀ i, X i) (k : ℕ) : Prop :=
  ∀ i < k, ∀ j ∈ Jset P T β i, v i j = t j ∧
    ∀ w, P.possDir w j = true → ¬ (w ∈ T ∧ β w = β j) → v i w = p j w

/-- **Lemma 7 (3)** of the appendix, as a property of `P`, `T` and `β`: in a compatible diagram,
a parent `x` of a vertex `V` of a c-component of `G[H^{≤i}]` meeting `B_i`, with `x` in the same
earlier bucket as `V`, lies in `J_i`. -/
def Lemma73 (P : PMG n) (M0 : ADMG n) (T : Finset (Fin n)) (β : Fin n → ℕ) : Prop :=
  ∀ G : ADMG n, G.WF → MEC M0 G.mag → ∀ i, ∀ C ∈ G.ccomps (pre T β (i + 1)),
    (C ∩ bucket T β i).Nonempty → ∀ V ∈ C, ∀ x ∈ T, β x = β V → β V < i → G.dir x V = true →
      x ∈ Jset P T β i

/-- The checks give agreement on every c-component that meets the bucket. -/
theorem agree (hP : IsPAG P M0) (S : SCM n X L U) (hc : S.toMech.CompatPAG M0)
    {T : Finset (Fin n)} {β : Fin n → ℕ} {p : Fin n → ∀ i, X i} {t : ∀ i, X i}
    {v : ℕ → ∀ i, X i} {k : ℕ} (check1 : Check1 P T β p t) (check2 : Check2 P T β p t v k)
    (h73 : Lemma73 P M0 T β) {i : ℕ} (hi : i < k) {C : Finset (Fin n)}
    (hC : C ∈ S.toMech.diag.ccomps (pre T β (i + 1))) (hmeet : (C ∩ bucket T β i).Nonempty) :
    ∀ j ∈ C, t j = v i j ∧ ∀ w ∈ S.pa j, p j w = v i w := by
  have hsym : ∀ a b, S.toMech.diag.bi a b = S.toMech.diag.bi b a := S.toMech.diag_wf.2.2.1
  obtain ⟨r, hr⟩ := hmeet
  obtain ⟨hrC, hrB⟩ := Finset.mem_inter.mp hr
  have hrH := bucket_subset_pre T β i hrB
  have hCH := ccomps_subset hC
  -- Lemma 4: the c-component lies in `J_i`
  have inJ : ∀ j ∈ C, j ∈ Jset P T β i := by
    intro j hj
    obtain ⟨w0, hw0, rfl⟩ := Finset.mem_image.mp hC
    have e := ccOf_eq_of_mem hsym hw0 hrC
    rw [← e] at hj
    have reach : Reach S.toMech.diag.bi (Finset.univ \ pre T β (i + 1)) r j :=
      reach_iff_mem_reachSet.mpr hj
    simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨r, hrB, LabLean.Bridge.MecCtf.cc_subset_pc hP S.toMech hc _ hrH reach⟩
  intro j hj
  have hjH := hCH hj
  have hjT : j ∈ T := (Finset.mem_filter.mp hjH).1
  refine ⟨(check2 i hi j (inJ j hj)).1.symm, fun w hw => ?_⟩
  have hpd : P.possDir w j = true := Mech.possDir_of_mem_pa hP hc hw
  by_cases hsame : w ∈ T ∧ β w = β j
  · have hwJ : w ∈ Jset P T β i := by
      have hjle : β j < i + 1 := (Finset.mem_filter.mp hjH).2
      by_cases hji : β j = i
      · have hwB : w ∈ bucket T β i := Finset.mem_filter.mpr ⟨hsame.1, hsame.2.trans hji⟩
        simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨w, hwB, bucket_subset_pre T β i hwB, bucket_subset_pre T β i hwB, Or.inl rfl⟩
      · exact h73 S.toMech.diag S.toMech.diag_wf hc i C hC ⟨r, hr⟩ j hj w hsame.1 hsame.2
          (by omega) ((S.toMech.diag_dir).mpr hw)
    rw [check1 j hjT w hsame.1 hsame.2 hpd, (check2 i hi w hwJ).1]
  · exact ((check2 i hi j (inJ j hj)).2 w hpd hsame).symm

/-! ## Theorem 1, "if" -/

theorem fixP_empty (S : SCM n X L U) (p : Fin n → ∀ i, X i) (t : ∀ i, X i) :
    fixP S p t ∅ = 1 := by
  unfold fixP
  rw [← SCM.P_true S]
  exact SCM.P_congr_inst S _ _ fun u => by simp

/-- The bucket recurrence applied up to every prefix. -/
theorem fixP_pre (hP : IsPAG P M0) (S : SCM n X L U) (hc : S.toMech.CompatPAG M0)
    (hpos : ∀ v, 0 < S.Q Finset.univ v) {T : Finset (Fin n)} {β : Fin n → ℕ}
    {p : Fin n → ∀ i, X i} {t : ∀ i, X i} {v : ℕ → ∀ i, X i} {k : ℕ}
    (check1 : Check1 P T β p t) (check2 : Check2 P T β p t v k) (h73 : Lemma73 P M0 T β) :
    ∀ i ≤ k, fixP S p t (pre T β i) =
      ∏ l ∈ Finset.range i, S.Q (pre T β (l + 1)) (v l) / S.Q (pre T β l) (v l) := by
  intro i
  induction i with
  | zero =>
    intro _
    have e : pre T β 0 = ∅ := by
      ext w
      simp [pre]
    rw [e, fixP_empty, Finset.prod_range_zero]
  | succ i ih =>
    intro hik
    rw [Finset.prod_range_succ, ← ih (by omega), ← pre_succ_sdiff T β i]
    exact step S hpos p t (v i) fun C hC hm =>
      agree hP S hc check1 check2 h73 (by omega) hC hm

/-- **Theorem 1, "if"** (`thm: identification of a counterfactual factor`).  If both assignment
checks hold for the buckets of `T` (indices below `k`) and Lemma 7 (3) holds, then in every
compatible SCM with a positive observational distribution
`Q[T⋆](t) = ∏_i Q[H^{≤i}](v^i) / Q[H^{≤i-1}](v^i)`. -/
theorem thm1_if (hP : IsPAG P M0) (S : SCM n X L U) (hc : S.toMech.CompatPAG M0)
    (hpos : ∀ v, 0 < S.Q Finset.univ v) {T : Finset (Fin n)} {β : Fin n → ℕ}
    {p : Fin n → ∀ i, X i} {t : ∀ i, X i} {v : ℕ → ∀ i, X i} {k : ℕ} (hk : ∀ w ∈ T, β w < k)
    (check1 : Check1 P T β p t) (check2 : Check2 P T β p t v k) (h73 : Lemma73 P M0 T β) :
    ctfQ S P p t T =
      ∏ l ∈ Finset.range k, S.Q (pre T β (l + 1)) (v l) / S.Q (pre T β l) (v l) := by
  have e : pre T β k = T := Finset.filter_true_of_mem hk
  have h := fixP_pre hP S hc hpos check1 check2 h73 k le_rfl
  rw [e] at h
  rw [ctfQ_eq_fixP hP S hc]
  exact h

/-- **Theorem 1, "if", as an expression in `Q[T]`.**  With the bucket order of `P` (every edge
between different buckets has an arrowhead at the later bucket), each prefix is ancestral in every
compatible `G[T]`, so each c-factor is a marginal of `Q[T]` (Tian 2004, Lemma 3). -/
theorem thm1_if_marg (hP : IsPAG P M0) (S : SCM n X L U) (hc : S.toMech.CompatPAG M0)
    (hpos : ∀ v, 0 < S.Q Finset.univ v) {T : Finset (Fin n)} {β : Fin n → ℕ}
    (hβ : ∀ a b, P.adj a b = true → β a < β b → P.m a b = some .arrow)
    {p : Fin n → ∀ i, X i} {t : ∀ i, X i} {v : ℕ → ∀ i, X i} {k : ℕ} (hk : ∀ w ∈ T, β w < k)
    (check1 : Check1 P T β p t) (check2 : Check2 P T β p t v k) (h73 : Lemma73 P M0 T β) :
    ctfQ S P p t T = ∏ l ∈ Finset.range k,
      margSum (T \ pre T β (l + 1)) (v l) (S.Q T) / margSum (T \ pre T β l) (v l) (S.Q T) := by
  have anc : ∀ i, S.toMech.diag.AncestralIn T (pre T β i) := by
    intro i a ha b hb hab
    have hb' := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨ha, lt_of_le_of_lt (anc_forward hP hc β hβ hab) hb'.2⟩
  have hsub : ∀ i, pre T β i ⊆ T := fun i => Finset.filter_subset _ _
  rw [thm1_if hP S hc hpos hk check1 check2 h73]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← SCM.Q_marg_ancestral S rfl (hsub (l + 1)) (anc (l + 1)),
    ← SCM.Q_marg_ancestral S rfl (hsub l) (anc l)]

/-! ## Singleton buckets and satisfiability -/

/-- With singleton buckets, Lemma 7 (3) holds: no parent shares a bucket with its child. -/
theorem lemma73_of_injective {T : Finset (Fin n)} {β : Fin n → ℕ}
    (hβ : ∀ x ∈ T, ∀ y ∈ T, β x = β y → x = y) : Lemma73 P M0 T β := by
  intro G hG _ i C hC _ V hV x hx hxV _ hdir
  have hVT : V ∈ T := (Finset.mem_filter.mp (ccomps_subset hC hV)).1
  have e := hβ x hx V hVT hxV
  subst e
  rw [hG.dir_irrefl] at hdir
  exact absurd hdir Bool.false_ne_true

/-- **Theorem 1, "if", with singleton buckets** (unconditional). -/
theorem thm1_if_singleton (hP : IsPAG P M0) (S : SCM n X L U) (hc : S.toMech.CompatPAG M0)
    (hpos : ∀ v, 0 < S.Q Finset.univ v) {T : Finset (Fin n)} {β : Fin n → ℕ}
    (hinj : ∀ x ∈ T, ∀ y ∈ T, β x = β y → x = y)
    {p : Fin n → ∀ i, X i} {t : ∀ i, X i} {v : ℕ → ∀ i, X i} {k : ℕ} (hk : ∀ w ∈ T, β w < k)
    (check1 : Check1 P T β p t) (check2 : Check2 P T β p t v k) :
    ctfQ S P p t T =
      ∏ l ∈ Finset.range k, S.Q (pre T β (l + 1)) (v l) / S.Q (pre T β l) (v l) :=
  thm1_if hP S hc hpos hk check1 check2 (lemma73_of_injective hinj)

/-- The checks hold when the retained values, the interventions and every `v^i` are one
assignment `w`. -/
theorem checks_witness (P : PMG n) (T : Finset (Fin n)) (β : Fin n → ℕ) (w : ∀ i, X i)
    (k : ℕ) : Check1 P T β (fun _ => w) w ∧ Check2 P T β (fun _ => w) w (fun _ => w) k :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => ⟨rfl, fun _ _ _ => rfl⟩⟩

/-- The random-function SCM (`Zero.rfSCM`) has a positive observational distribution in the form
`Q[V](v) > 0`. -/
theorem rf_Q_pos (G : ADMG n) (hG : G.WF) (v : ∀ i, X i) :
    0 < (Zero.rfSCM (X := X) G hG).Q Finset.univ v := by
  have h := Zero.rf_observational_pos (X := X) G hG v
  unfold SCM.Q SCM.Pdo
  refine lt_of_lt_of_eq h (SCM.P_congr_inst _ _ _ fun u => ?_)
  rw [Finset.sdiff_self]
  exact ⟨fun e i _ => congrFun e i, fun h => funext fun i => h i (Finset.mem_univ i)⟩

/-- The hypotheses of `thm1_if_singleton` hold together: the random-function SCM on the reference
MAG of the class is compatible and positive, the index `β v = v` gives singleton buckets, and one
assignment passes both checks. -/
theorem thm1_witness (hP : IsPAG P M0) (T : Finset (Fin n)) (w : ∀ i, X i) (k : ℕ) :
    (Zero.rfSCM (X := X) M0 hP.1.wf).toMech.CompatPAG M0 ∧
      (∀ v, 0 < (Zero.rfSCM (X := X) M0 hP.1.wf).Q Finset.univ v) ∧
      (∀ x ∈ T, ∀ y ∈ T, (fun v : Fin n => v.1) x = (fun v : Fin n => v.1) y → x = y) ∧
      Check1 P T (fun v => v.1) (fun _ => w) w ∧
      Check2 P T (fun v => v.1) (fun _ => w) w (fun _ => w) k := by
  refine ⟨Zero.rf_compat _ _ ?_, rf_Q_pos _ _, fun x _ y _ h => Fin.ext h,
    checks_witness P T _ w k⟩
  rw [ADMG.mag_self hP.1]
  exact MEC.refl hP.1

end Mec.CtfMec.FactorId
