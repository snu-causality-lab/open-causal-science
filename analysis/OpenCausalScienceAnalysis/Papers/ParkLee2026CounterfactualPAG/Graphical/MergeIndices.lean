import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.Merge

set_option linter.unusedSectionVars false

/-!
# Proposition 2 (`prop: merging`): the summation indices `𝐛`

`Merge.Past.merging` writes the ancestral sum `P(y⋆)` as a sum over the admissible assignments
that are constant on the final symbol groups.  The manuscript writes the same sum as `∑_𝐛`: one
summation index per group that contains no queried (specified) value.  This file proves that
reindexing.

* `SameIdx`, `Fixed`, `rep`: two responses in one group, a group containing a queried response,
  and the least response of a group.
* `FreeRep B`: the summation indices `𝐛`, one per group without a queried response (its least
  response).
* `assign B β`: the assignment that gives every group its queried value or the value `β` gives
  its summation index.
* `indexEquiv` (**the bijection**): if no group contains two distinct specified values (`merge`
  does not return zero), the admissible group-constant assignments correspond one-to-one to the
  assignments `β` of one value per summation index.
* `sum_indices`, `merging_indices`, `merging_indices_of_compatible`: Proposition 2 in the
  manuscript's form `P(y⋆) = ∑_𝐛 P(T⋆ = t)`, the sum ranging over `β`.
* `merging_conflict`: if some group contains two distinct specified values, `P(y⋆) = 0`.
-/

open Finset

namespace Mec.CtfMec.Merge

variable {n m : ℕ} {X : Fin n → Type}

namespace Past

variable (R : Past X m)

/-! ## Symbol groups -/

theorem gen_symm {B : Fin m → Fin m → Prop} {a b : Sym X m} (h : R.Gen B a b) : R.Gen B b a := by
  obtain ⟨i, j, hij, h⟩ := h
  exact ⟨i, j, hij, h.symm.imp And.symm And.symm⟩

theorem same_symm {B : Fin m → Fin m → Prop} {a b : Sym X m} (h : R.Same B a b) :
    R.Same B b a := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact Relation.ReflTransGen.head (R.gen_symm step) ih

theorem same_trans {B : Fin m → Fin m → Prop} {a b c : Sym X m} (h₁ : R.Same B a b)
    (h₂ : R.Same B b c) : R.Same B a c :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Two different symbols of one group are responses. -/
theorem same_cases {B : Fin m → Fin m → Prop} {a b : Sym X m} (h : R.Same B a b) :
    a = b ∨ ((∃ i, a = R.resp i) ∧ ∃ j, b = R.resp j) := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail b c _ step ih =>
    obtain ⟨i, j, _, hs⟩ := step
    have hb : ∃ k, b = R.resp k := by
      rcases hs with ⟨e, _⟩ | ⟨e, _⟩
      · exact ⟨i, e⟩
      · exact ⟨j, e⟩
    have hc : ∃ k, c = R.resp k := by
      rcases hs with ⟨_, e⟩ | ⟨_, e⟩
      · exact ⟨j, e⟩
      · exact ⟨i, e⟩
    right
    rcases ih with e | ⟨ha, _⟩
    · subst e
      exact ⟨hb, hc⟩
    · exact ⟨ha, hc⟩

/-- Two responses in one group. -/
def SameIdx (B : Fin m → Fin m → Prop) (i j : Fin m) : Prop := R.Same B (R.resp i) (R.resp j)

/-- The group of response `i` contains a queried response. -/
def Fixed (B : Fin m → Fin m → Prop) (i : Fin m) : Prop :=
  ∃ k, R.SameIdx B i k ∧ R.value k ≠ none

theorem fixed_of_same {B : Fin m → Fin m → Prop} {i j : Fin m} (h : R.SameIdx B i j)
    (hi : R.Fixed B i) : R.Fixed B j := by
  obtain ⟨k, hk, hv⟩ := hi
  exact ⟨k, R.same_trans (R.same_symm h) hk, hv⟩

/-- The least response of the group of `i`. -/
noncomputable def rep (B : Fin m → Fin m → Prop) (i : Fin m) : Fin m := by
  classical
  exact (Finset.univ.filter fun k => R.SameIdx B i k).min'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩

theorem rep_same (B : Fin m → Fin m → Prop) (i : Fin m) : R.SameIdx B i (R.rep B i) := by
  classical
  unfold rep
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

theorem rep_le (B : Fin m → Fin m → Prop) {i k : Fin m} (h : R.SameIdx B i k) : R.rep B i ≤ k := by
  classical
  unfold rep
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem rep_congr (B : Fin m → Fin m → Prop) {i j : Fin m} (h : R.SameIdx B i j) :
    R.rep B i = R.rep B j :=
  le_antisymm (R.rep_le B (R.same_trans h (R.rep_same B j)))
    (R.rep_le B (R.same_trans (R.same_symm h) (R.rep_same B i)))

theorem rep_rep (B : Fin m → Fin m → Prop) (i : Fin m) : R.rep B (R.rep B i) = R.rep B i :=
  (R.rep_congr B (R.rep_same B i)).symm

/-- The summation indices `𝐛`: the least response of each group without a queried response. -/
def FreeRep (B : Fin m → Fin m → Prop) : Type :=
  {i : Fin m // ¬ R.Fixed B i ∧ R.rep B i = i}

noncomputable instance (B : Fin m → Fin m → Prop) : Fintype (R.FreeRep B) := by
  classical
  unfold FreeRep
  infer_instance

instance (B : Fin m → Fin m → Prop) : DecidableEq (R.FreeRep B) := by
  unfold FreeRep
  infer_instance

/-! ## The assignment given by values of the summation indices -/

theorem resp_of_value {k : Fin m} {y : X (R.var k)} (h : R.value k = some y) :
    R.resp k = .spec ⟨R.var k, y⟩ := by
  unfold resp
  simp [h]

theorem ev_resp_of_value (σ : R.Assignment) {k : Fin m} {y : X (R.var k)}
    (h : R.value k = some y) : R.ev σ (R.resp k) = ⟨R.var k, y⟩ := by
  rw [R.resp_of_value h]
  rfl

/-- Without a conflict, two queried responses of one group have the same value. -/
theorem spec_eq_of_same {B : Fin m → Fin m → Prop} (free : ¬ R.Conflict B) {j k : Fin m}
    {y : X (R.var j)} {y' : X (R.var k)} (hy : R.value j = some y) (hy' : R.value k = some y')
    (hs : R.SameIdx B j k) : (⟨R.var j, y⟩ : Σ t, X t) = ⟨R.var k, y'⟩ := by
  by_contra hne
  apply free
  refine ⟨⟨R.var j, y⟩, ⟨R.var k, y'⟩, hne, ?_⟩
  have h : R.Same B (R.resp j) (R.resp k) := hs
  rw [R.resp_of_value hy, R.resp_of_value hy'] at h
  exact h

theorem sigma_extract [∀ t, Inhabited (X t)] {t : Fin n} {p : Σ t, X t} (h : p.1 = t) :
    (⟨t, extract t p⟩ : Σ t, X t) = p := by
  obtain ⟨s, x⟩ := p
  simp only at h
  subst h
  rw [extract_mk]

variable [∀ t, Inhabited (X t)]

/-- The value of a group without a queried response, given values of the summation indices. -/
def freeVal (B : Fin m → Fin m → Prop) (β : (r : R.FreeRep B) → X (R.var r.1))
    (r : R.FreeRep B) : Σ t, X t :=
  ⟨R.var r.1, β r⟩

/-- The value of the group of response `j`: its queried value, or the value of its summation
index. -/
noncomputable def groupValue (B : Fin m → Fin m → Prop) (β : (r : R.FreeRep B) → X (R.var r.1))
    (j : Fin m) : Σ t, X t := by
  classical
  exact if h : R.Fixed B j then R.ev (fun _ => default) (R.resp (Classical.choose h))
    else R.freeVal B β ⟨R.rep B j,
      fun hf => h (R.fixed_of_same (R.same_symm (R.rep_same B j)) hf), R.rep_rep B j⟩

/-- The assignment given by values `β` of the summation indices. -/
noncomputable def assign (B : Fin m → Fin m → Prop) (β : (r : R.FreeRep B) → X (R.var r.1)) :
    R.Assignment :=
  fun j => extract (R.var j) (R.groupValue B β j)

theorem groupValue_fst {B : Fin m → Fin m → Prop} (hB : R.Respects B)
    (β : (r : R.FreeRep B) → X (R.var r.1)) (j : Fin m) : (R.groupValue B β j).1 = R.var j := by
  unfold groupValue
  split_ifs with h
  · rw [R.ev_fst, ← R.owner_resp j]
    exact (R.owner_of_same hB (Classical.choose_spec h).1).symm
  · show R.var (R.rep B j) = R.var j
    have e := R.owner_of_same hB (R.rep_same B j)
    rw [R.owner_resp, R.owner_resp] at e
    exact e.symm

theorem assign_sigma {B : Fin m → Fin m → Prop} (hB : R.Respects B)
    (β : (r : R.FreeRep B) → X (R.var r.1)) (j : Fin m) :
    (⟨R.var j, R.assign B β j⟩ : Σ t, X t) = R.groupValue B β j :=
  sigma_extract (R.groupValue_fst hB β j)

theorem assign_admissible {B : Fin m → Fin m → Prop} (hB : R.Respects B) (free : ¬ R.Conflict B)
    (β : (r : R.FreeRep B) → X (R.var r.1)) : R.Admissible (R.assign B β) := by
  intro j y hy
  have hfix : R.Fixed B j := ⟨j, Relation.ReflTransGen.refl, by simp [hy]⟩
  have key : R.groupValue B β j = ⟨R.var j, y⟩ := by
    unfold groupValue
    rw [dif_pos hfix]
    have s := Classical.choose_spec hfix
    obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.mp s.2
    rw [R.ev_resp_of_value _ hy']
    exact (R.spec_eq_of_same free hy hy' s.1).symm
  have e := (R.assign_sigma hB β j).trans key
  exact eq_of_heq (Sigma.mk.inj e).2

theorem groupValue_congr {B : Fin m → Fin m → Prop} (free : ¬ R.Conflict B)
    (β : (r : R.FreeRep B) → X (R.var r.1)) {i j : Fin m} (h : R.SameIdx B i j) :
    R.groupValue B β i = R.groupValue B β j := by
  unfold groupValue
  by_cases hi : R.Fixed B i
  · have hj := R.fixed_of_same h hi
    rw [dif_pos hi, dif_pos hj]
    have si := Classical.choose_spec hi
    have sj := Classical.choose_spec hj
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp si.2
    obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.mp sj.2
    rw [R.ev_resp_of_value _ hy, R.ev_resp_of_value _ hy']
    exact R.spec_eq_of_same free hy hy' (R.same_trans (R.same_symm si.1) (R.same_trans h sj.1))
  · have hj : ¬ R.Fixed B j := fun hj => hi (R.fixed_of_same (R.same_symm h) hj)
    rw [dif_neg hi, dif_neg hj]
    exact congrArg (R.freeVal B β) (Subtype.ext (R.rep_congr B h))

/-- The assignment given by `β` is constant on the final symbol groups. -/
theorem assign_constant {B : Fin m → Fin m → Prop} (hB : R.Respects B) (free : ¬ R.Conflict B)
    (β : (r : R.FreeRep B) → X (R.var r.1)) :
    ∀ a b, R.Same B a b → R.ev (R.assign B β) a = R.ev (R.assign B β) b := by
  intro a b h
  rcases R.same_cases h with e | ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
  · rw [e]
  · have adm := R.assign_admissible hB free β
    rw [R.ev_resp adm i, R.ev_resp adm j, R.assign_sigma hB β i, R.assign_sigma hB β j]
    exact R.groupValue_congr free β h

/-- An admissible group-constant assignment is the assignment given by its own values at the
summation indices. -/
theorem assign_restrict {B : Fin m → Fin m → Prop} (hB : R.Respects B) {σ : R.Assignment}
    (adm : R.Admissible σ) (gc : ∀ a b, R.Same B a b → R.ev σ a = R.ev σ b) :
    R.assign B (fun r => σ r.1) = σ := by
  funext j
  have key : R.groupValue B (fun r => σ r.1) j = ⟨R.var j, σ j⟩ := by
    unfold groupValue
    split_ifs with h
    · have s := Classical.choose_spec h
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp s.2
      rw [R.ev_resp_of_value _ hy]
      have e := gc _ _ s.1
      rw [R.ev_resp adm, R.ev_resp adm, adm _ _ hy] at e
      exact e.symm
    · have e := gc _ _ (R.rep_same B j)
      rw [R.ev_resp adm, R.ev_resp adm] at e
      exact e.symm
  have e := (R.assign_sigma hB _ j).trans key
  exact eq_of_heq (Sigma.mk.inj e).2

/-- The value of a summation index is the value `β` gives it. -/
theorem assign_rep {B : Fin m → Fin m → Prop} (hB : R.Respects B)
    (β : (r : R.FreeRep B) → X (R.var r.1)) (r : R.FreeRep B) : R.assign B β r.1 = β r := by
  have key : R.groupValue B β r.1 = ⟨R.var r.1, β r⟩ := by
    unfold groupValue
    rw [dif_neg r.2.1]
    show R.freeVal B β _ = R.freeVal B β r
    exact congrArg (R.freeVal B β) (Subtype.ext r.2.2)
  have e := (R.assign_sigma hB β r.1).trans key
  exact eq_of_heq (Sigma.mk.inj e).2

/-- **The last step of Proposition 2.**  If no group contains two distinct specified values,
the admissible assignments constant on the final symbol groups correspond one-to-one to the
assignments of one value to each summation index `𝐛`. -/
noncomputable def indexEquiv {B : Fin m → Fin m → Prop} (hB : R.Respects B)
    (free : ¬ R.Conflict B) :
    {σ : R.Assignment // R.Admissible σ ∧ ∀ a b, R.Same B a b → R.ev σ a = R.ev σ b} ≃
      ((r : R.FreeRep B) → X (R.var r.1)) where
  toFun σ := fun r => σ.1 r.1
  invFun β := ⟨R.assign B β, R.assign_admissible hB free β, R.assign_constant hB free β⟩
  left_inv σ := Subtype.ext (R.assign_restrict hB σ.2.1 σ.2.2)
  right_inv β := funext fun r => R.assign_rep hB β r

/-! ## Proposition 2 with the summation indices -/

/-- Admissible and constant on the final symbol groups. -/
def Constant (B : Fin m → Fin m → Prop) (σ : R.Assignment) : Prop :=
  R.Admissible σ ∧ ∀ a b, R.Same B a b → R.ev σ a = R.ev σ b

variable {L : Type} {U : L → Type} [DecidableEq L] [Fintype L] [∀ l, Fintype (U l)]
  [∀ t, Fintype (X t)] [∀ t, DecidableEq (X t)]

/-- The sum over admissible group-constant assignments is the sum over the values of the
summation indices. -/
theorem sum_indices (M : SCM n X L U) {B : Fin m → Fin m → Prop} (hB : R.Respects B)
    (free : ¬ R.Conflict B) (E : R.Assignment → (∀ l, U l) → Prop) :
    (∑ σ : R.Assignment, @SCM.P n X L U _ _ _ M (fun u => R.Admissible σ ∧
        (∀ a b, R.Same B a b → R.ev σ a = R.ev σ b) ∧ E σ u) (Classical.decPred _)) =
      ∑ β : (r : R.FreeRep B) → X (R.var r.1),
        @SCM.P n X L U _ _ _ M (E (R.assign B β)) (Classical.decPred _) := by
  classical
  have split : ∀ σ, @SCM.P n X L U _ _ _ M (fun u => R.Admissible σ ∧
        (∀ a b, R.Same B a b → R.ev σ a = R.ev σ b) ∧ E σ u) (Classical.decPred _) =
      if R.Constant B σ then @SCM.P n X L U _ _ _ M (E σ) (Classical.decPred _) else 0 := by
    intro σ
    unfold SCM.P
    by_cases hc : R.Constant B σ
    · rw [if_pos hc]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases he : E σ u
      · rw [if_pos ⟨hc.1, hc.2, he⟩, if_pos he]
      · rw [if_neg (fun h => he h.2.2), if_neg he]
    · rw [if_neg hc]
      exact Finset.sum_eq_zero fun u _ => if_neg (fun h => hc ⟨h.1, h.2.1⟩)
  rw [Finset.sum_congr rfl fun σ _ => split σ, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun σ r => σ r.1) (R.assign B) (fun _ _ => Finset.mem_univ _)
    (fun β _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, R.assign_admissible hB free β,
      R.assign_constant hB free β⟩)
    (fun σ hσ => ?_) (fun β _ => funext fun r => R.assign_rep hB β r) (fun σ hσ => ?_)
  · have h := (Finset.mem_filter.mp hσ).2
    exact R.assign_restrict hB h.1 h.2
  · have h := (Finset.mem_filter.mp hσ).2
    show _ = @SCM.P n X L U _ _ _ M (E (R.assign B fun r => σ r.1)) (Classical.decPred _)
    rw [R.assign_restrict hB h.1 h.2]

/-- **Proposition 2 (`prop: merging`)** in the manuscript's form `P(y⋆) = ∑_𝐛 P(T⋆ = t)`: if
`merge` does not return zero (no group contains two distinct specified values), the ancestral
sum equals the sum, over one value per summation index, of the probability of the retained
equalities. -/
theorem merging_indices (M : SCM n X L U) {dom : Fin n → Finset (Fin n)}
    (hpa : ∀ v, M.pa v ⊆ dom v) (hself : ∀ v, v ∉ dom v) (hW : R.WellFormed)
    {B : Fin m → Fin m → Prop} (hB : R.Respects B) (hS : R.Stable dom B)
    (I : Finset (Fin m)) (cover : ∀ j, ∃ i ∈ I, B i j) (free : ¬ R.Conflict B) :
    (∑ σ : R.Assignment, @SCM.P n X L U _ _ _ M (fun u => R.Admissible σ ∧
        ∀ i, R.Holds M.toMech dom σ u i) (Classical.decPred _)) =
      ∑ β : (r : R.FreeRep B) → X (R.var r.1), @SCM.P n X L U _ _ _ M
        (fun u => ∀ i ∈ I, R.Holds M.toMech dom (R.assign B β) u i) (Classical.decPred _) :=
  (R.merging M hpa hself hW hB hS I cover).trans
    (R.sum_indices M hB free fun σ u => ∀ i ∈ I, R.Holds M.toMech dom σ u i)

/-- If a group contains two distinct specified values, the ancestral sum is zero (`merge`
returns 0). -/
theorem merging_conflict (M : SCM n X L U) {dom : Fin n → Finset (Fin n)}
    (hpa : ∀ v, M.pa v ⊆ dom v) (hself : ∀ v, v ∉ dom v) (hW : R.WellFormed)
    {B : Fin m → Fin m → Prop} (hB : R.Respects B) (hS : R.Stable dom B)
    (conflict : R.Conflict B) :
    (∑ σ : R.Assignment, @SCM.P n X L U _ _ _ M (fun u => R.Admissible σ ∧
        ∀ i, R.Holds M.toMech dom σ u i) (Classical.decPred _)) = 0 := by
  refine Finset.sum_eq_zero fun σ _ => ?_
  unfold SCM.P
  exact Finset.sum_eq_zero fun u _ => if_neg fun h =>
    R.conflict_zero M.toMech hpa hself hW hB hS conflict h.1 u h.2

section Compatible

variable {P : PMG n} {M0 : ADMG n}

/-- Proposition 2 with the summation indices for a compatible SCM, with the PAST interventions
on the possible parents. -/
theorem merging_indices_of_compatible (hP : IsPAG P M0) (M : SCM n X L U)
    (hc : M.toMech.CompatPAG M0) (hW : R.WellFormed) {B : Fin m → Fin m → Prop}
    (hB : R.Respects B) (hS : R.Stable (possPa P) B) (I : Finset (Fin m))
    (cover : ∀ j, ∃ i ∈ I, B i j) (free : ¬ R.Conflict B) :
    (∑ σ : R.Assignment, @SCM.P n X L U _ _ _ M (fun u => R.Admissible σ ∧
        ∀ i, R.Holds M.toMech (possPa P) σ u i) (Classical.decPred _)) =
      ∑ β : (r : R.FreeRep B) → X (R.var r.1), @SCM.P n X L U _ _ _ M
        (fun u => ∀ i ∈ I, R.Holds M.toMech (possPa P) (R.assign B β) u i)
        (Classical.decPred _) :=
  R.merging_indices M (pa_subset_possPa hP M.toMech hc) (self_notMem_possPa hP) hW hB hS I cover
    free

end Compatible

/-! ## Satisfiability of the hypotheses -/

/-- The finest partition (each equality its own block) respects the variables, is stable,
is covered by all equalities and has no conflict. -/
theorem finest_witness (dom : Fin n → Finset (Fin n)) :
    R.Respects (· = ·) ∧ R.Stable dom (· = ·) ∧ (∀ j, ∃ i ∈ (Finset.univ : Finset (Fin m)), i = j) ∧
      ¬ R.Conflict (· = ·) := by
  have same : ∀ a b : Sym X m, R.Same (· = ·) a b → a = b := by
    intro a b h
    induction h with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨i, j, hij, hs⟩ := step
      subst hij
      rcases hs with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> exact ih.trans (e₁.trans e₂.symm)
  refine ⟨fun i j h => by subst h; rfl, fun i j h t _ => by subst h; exact .refl,
    fun j => ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
  rintro ⟨p, q, hne, h⟩
  exact hne (Sym.spec.inj (same _ _ h))

end Past

end Mec.CtfMec.Merge
