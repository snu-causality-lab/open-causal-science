import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.Zero
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.Hardness

set_option linter.unusedSectionVars false

/-!
# Appendix B.2: the certificate and the reduction from betweenness

Source: `sections/Appendix_Complexity.tex`, Proposition `prop: hardness of structural zero
detection` and its proof, manuscript `40459ca`.  `Hardness.lean` (phase 1) proves the
betweenness gadget; this file proves the rest of the reduction's correctness and the correctness
of the certificate used for membership in coNP.  Running times are not formalized.

* `positive_iff_certificate` (**membership in coNP**): `P(y⋆) > 0` in some compatible SCM exactly
  when some causal diagram whose induced MAG is in the class admits an assignment of the
  responses that extends the query and agrees at equal actual parent assignments (conditions
  1–3 of the certificate).
* `keyDAG`, `isPAG_allCircles`: complete DAGs are MAGs of one class, whose PAG has a circle at
  every endpoint (`allCircles`).
* `Betweenness`, `Betweenness.Satisfiable`; the layout of the reduction: `r` selectors, `s`
  element variables, `t` auxiliary variables `W_i`, and distinct selector codes `code i`.
* `satisfiable_of_event`: if the query `ε_𝕀` (one gadget per triple) holds at some exogenous value
  of any recursive SCM, on any domains with two distinct values, the instance is satisfiable.
* `event_positive`: if the instance is satisfiable, the random-function SCM on a complete DAG
  (compatible with the all-circle PAG, positive observational distribution) gives `ε_𝕀`
  positive probability.
* `reduction_correct`: `P(ε_𝕀) = 0` in every SCM compatible with the all-circle PAG exactly when
  the instance is unsatisfiable (Boolean domains).
-/

open Finset

namespace Mec.CtfMec.Reduction

open Mec Mec.CtfMec.Merge Mec.CtfMec.Zero

/-! ## The certificate -/

section Certificate

variable {n m : ℕ} {X : Fin n → Type} [∀ t, Inhabited (X t)] [∀ t, Fintype (X t)]
  [∀ t, DecidableEq (X t)] {P : PMG n} {M0 : ADMG n}

/-- **Membership in coNP, correctness of the certificate (Appendix B.2).**  `P(y⋆) > 0` in some
compatible SCM exactly when some diagram whose induced MAG is in the class admits an admissible
assignment that is consistent on the parents in the diagram. -/
theorem positive_iff_certificate (hP : IsPAG P M0) (R : Past X m) :
    (∃ (L : Type) (U : L → Type) (_ : Fintype L) (_ : DecidableEq L) (_ : ∀ l, Fintype (U l))
        (S : SCM n X L U), S.toMech.CompatPAG M0 ∧ 0 < pastSum R P S) ↔
      ∃ G : ADMG n, G.WF ∧ MEC M0 G.mag ∧ ∃ σ, R.Admissible σ ∧ Consistent R (diagPa G) σ := by
  constructor
  · rintro ⟨L, U, _, _, _, S, hc, pos⟩
    obtain ⟨σ, u, adm, holds⟩ := exists_of_pastSum_ne_zero (ne_of_gt pos)
    exact ⟨S.toMech.diag, S.toMech.diag_wf, hc, σ, adm, consistent_of_holds hP S.toMech hc holds⟩
  · rintro ⟨G, hG, hmag, σ, adm, cons⟩
    exact ⟨Roots n, RootU G X, inferInstance, inferInstance, inferInstance, rfSCM G hG,
      rf_compat G hG hmag, rf_pastSum_pos hP hG hmag adm cons⟩

end Certificate

/-! ## Complete DAGs and the all-circle PAG -/

section Complete

variable {N : ℕ}

/-- The complete DAG along a key: `a → b` when `key a < key b`. -/
def keyDAG (key : Fin N → ℕ) : ADMG N := ⟨fun a b => decide (key a < key b), fun _ _ => false⟩

theorem keyDAG_anc_le {key : Fin N → ℕ} {a b : Fin N} (h : (keyDAG key).Anc a b) :
    key a ≤ key b := by
  unfold ADMG.Anc Reach at h
  induction h with
  | refl => exact le_rfl
  | tail _ step ih => exact le_trans ih (le_of_lt (by simpa [keyDAG] using step.1))

theorem keyDAG_wf (key : Fin N → ℕ) : (keyDAG key).WF := by
  refine ⟨fun a => by simp [keyDAG], fun _ => rfl, fun _ _ => rfl, fun i j h anc => ?_⟩
  have h1 : key i < key j := by simpa [keyDAG] using h
  exact absurd (keyDAG_anc_le anc) (not_le.mpr h1)

theorem keyDAG_adj {key : Fin N → ℕ} (hkey : Function.Injective key) (a b : Fin N) (hab : a ≠ b) :
    (keyDAG key).adj a b = true := by
  have hk : key a ≠ key b := fun e => hab (hkey e)
  simp only [ADMG.adj, keyDAG, Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem keyDAG_isMAG {key : Fin N → ℕ} (hkey : Function.Injective key) : (keyDAG key).IsMAG := by
  refine ⟨keyDAG_wf key, fun i j h => ?_, fun i j h => ?_, fun i j hij hadj => ?_⟩
  · have h1 : key i < key j := by simpa [keyDAG] using h
    refine ⟨?_, rfl⟩
    simp only [keyDAG, decide_eq_false_iff_not, not_lt]
    omega
  · simp [keyDAG] at h
  · exfalso
    rw [keyDAG_adj hkey i j hij] at hadj
    exact Bool.noConfusion hadj

/-- In a graph whose vertices are pairwise adjacent, m-connection only needs distinct endpoints
outside the set. -/
theorem mconn_complete {G : ADMG N} (hadj : ∀ a b, a ≠ b → G.adj a b = true)
    (S : Finset (Fin N)) (a b : Fin N) : MConn G S a b ↔ a ≠ b ∧ a ∉ S ∧ b ∉ S := by
  constructor
  · intro h
    refine ⟨fun e => ?_, h.1, h.2.1⟩
    subst e
    exact not_mconn_self G S _ h
  · rintro ⟨hab, ha, hb⟩
    have := hadj a b hab
    simp only [ADMG.adj, Bool.or_eq_true] at this
    rcases this with (h | h) | h
    · exact mconn_of_edge G hab ha hb .fwd h
    · exact mconn_of_edge G hab ha hb .bwd h
    · exact mconn_of_edge G hab ha hb .bi h

/-- Any two complete DAGs are Markov equivalent MAGs. -/
theorem keyDAG_mec {key key' : Fin N → ℕ} (h : Function.Injective key)
    (h' : Function.Injective key') : MEC (keyDAG key) (keyDAG key') :=
  ⟨keyDAG_isMAG h', fun S a b => by
    rw [mconn_complete (keyDAG_adj h') S a b, mconn_complete (keyDAG_adj h) S a b]⟩

/-- The PMG with a circle at every endpoint of a complete skeleton. -/
def allCircles (N : ℕ) : PMG N := ⟨fun i j => if i = j then none else some .circle⟩

/-- The key of the reference complete DAG. -/
def fwdKey : Fin N → ℕ := fun v => v.1

theorem fwdKey_injective : Function.Injective (fwdKey (N := N)) := fun _ _ h => Fin.ext h

/-- **The all-circle PAG** (proof of Proposition `prop: hardness of structural zero detection`):
complete MAGs form one class, and no endpoint mark is invariant. -/
theorem isPAG_allCircles : IsPAG (allCircles N) (keyDAG (fwdKey (N := N))) := by
  have hf := fwdKey_injective (N := N)
  have hb : Function.Injective (fun v : Fin N => N - v.1) := fun a b h => by
    have := a.isLt
    have := b.isLt
    simp only at h
    exact Fin.ext (by omega)
  refine isPAG_of_circles (keyDAG_isMAG hf) (fun i j => ?_)
    [keyDAG fwdKey, keyDAG (fun v : Fin N => N - v.1)] ?_ (fun i j hadj => ?_)
  · by_cases hij : i = j
    · subst hij
      simp [allCircles, ADMG.adj, keyDAG]
    · simp [allCircles, hij, keyDAG_adj hf i j hij]
  · intro M hM
    simp at hM
    rcases hM with rfl | rfl
    · exact MEC.refl (keyDAG_isMAG hf)
    · exact keyDAG_mec hf hb
  · have hi := i.isLt
    have hj := j.isLt
    have hij : i.1 ≠ j.1 := by
      intro e
      have : i = j := Fin.ext e
      subst this
      simp [ADMG.adj, keyDAG] at hadj
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have h1 : ¬ (N - i.1 < N - j.1) := by omega
      have h2 : N - j.1 < N - i.1 := by omega
      exact ⟨⟨keyDAG (fun v : Fin N => N - v.1), by simp,
          (LabLean.Bridge.MecCtf.markAt_tail_iff _ j i).mpr
            ⟨decide_eq_false h1, rfl, decide_eq_true h2⟩⟩,
        ⟨keyDAG fwdKey, by simp,
          (LabLean.Bridge.MecCtf.markAt_arrow_iff _ i j).mpr (Or.inl (decide_eq_true h))⟩⟩
    · have h1 : ¬ (i.1 < j.1) := by omega
      have h2 : N - i.1 < N - j.1 := by omega
      exact ⟨⟨keyDAG fwdKey, by simp,
          (LabLean.Bridge.MecCtf.markAt_tail_iff _ j i).mpr
            ⟨decide_eq_false h1, rfl, decide_eq_true h⟩⟩,
        ⟨keyDAG (fun v : Fin N => N - v.1), by simp,
          (LabLean.Bridge.MecCtf.markAt_arrow_iff _ i j).mpr (Or.inl (decide_eq_true h2))⟩⟩

end Complete

/-! ## The reduction -/

/-- An instance of betweenness: triples of distinct elements of `Fin s`. -/
structure Betweenness (s t : ℕ) where
  x : Fin t → Fin s
  y : Fin t → Fin s
  z : Fin t → Fin s
  distinct : ∀ i, x i ≠ y i ∧ y i ≠ z i ∧ x i ≠ z i

/-- `ρ` places every middle element between its endpoints. -/
def Betweenness.Between {s t : ℕ} (I : Betweenness s t) (ρ : Fin s → ℕ) (i : Fin t) : Prop :=
  (ρ (I.x i) < ρ (I.y i) ∧ ρ (I.y i) < ρ (I.z i)) ∨ (ρ (I.z i) < ρ (I.y i) ∧ ρ (I.y i) < ρ (I.x i))

/-- Some total order (an injective ranking) satisfies every triple. -/
def Betweenness.Satisfiable {s t : ℕ} (I : Betweenness s t) : Prop :=
  ∃ ρ : Fin s → ℕ, Function.Injective ρ ∧ ∀ i, I.Between ρ i

section Layout

variable {r s t : ℕ}

/-- Selector `k`, element `a` and auxiliary variable `W_i` among the `r + s + t` variables. -/
def selV (k : Fin r) : Fin (r + s + t) := ⟨k.1, by have := k.isLt; omega⟩
def elemV (a : Fin s) : Fin (r + s + t) := ⟨r + a.1, by have := a.isLt; omega⟩
def auxV (i : Fin t) : Fin (r + s + t) := ⟨r + s + i.1, by have := i.isLt; omega⟩

/-- The selectors `𝐓`. -/
def selSet : Finset (Fin (r + s + t)) := Finset.univ.filter fun v => v.1 < r

/-- The selector assignment `𝐭_i`, by its code (other variables: `false`). -/
def selVal (code : Fin t → Fin r → Bool) (i : Fin t) (v : Fin (r + s + t)) : Bool :=
  if h : v.1 < r then code i ⟨v.1, h⟩ else false

theorem elemV_inj {a b : Fin s} (h : (elemV a : Fin (r + s + t)) = elemV b) : a = b := by
  apply Fin.ext
  have := congrArg Fin.val h
  dsimp [elemV] at this
  omega

theorem elemV_ne {a b : Fin s} (h : a ≠ b) : (elemV a : Fin (r + s + t)) ≠ elemV b :=
  fun e => h (elemV_inj e)

theorem auxV_ne_elemV (i : Fin t) (a : Fin s) : (auxV i : Fin (r + s + t)) ≠ elemV a := by
  intro h
  have := congrArg Fin.val h
  have := a.isLt
  dsimp [elemV, auxV] at *
  omega

theorem elemV_not_sel (a : Fin s) : (elemV a : Fin (r + s + t)) ∉ selSet := by
  simp only [selSet, Finset.mem_filter, Finset.mem_univ, true_and, elemV]
  omega

theorem auxV_not_sel (i : Fin t) : (auxV i : Fin (r + s + t)) ∉ selSet := by
  simp only [selSet, Finset.mem_filter, Finset.mem_univ, true_and, auxV]
  omega

theorem selV_mem (k : Fin r) : (selV k : Fin (r + s + t)) ∈ selSet := by
  simp only [selSet, Finset.mem_filter, Finset.mem_univ, true_and, selV]
  exact k.isLt

theorem selV_ne_elemV (k : Fin r) (a : Fin s) : (selV k : Fin (r + s + t)) ≠ elemV a := by
  intro h
  have := congrArg Fin.val h
  have := k.isLt
  dsimp [selV, elemV] at *
  omega

theorem selV_ne_auxV (k : Fin r) (i : Fin t) : (selV k : Fin (r + s + t)) ≠ auxV i := by
  intro h
  have := congrArg Fin.val h
  have := k.isLt
  dsimp [selV, auxV] at *
  omega

theorem selVal_selV (code : Fin t → Fin r → Bool) (i : Fin t) (k : Fin r) :
    selVal code i (selV k : Fin (r + s + t)) = code i k := by
  simp [selVal, selV]

/-- The query `ε_𝕀`: one gadget per triple, under the selector assignment of the triple. -/
def Event {X : Fin (r + s + t) → Type} {L : Type} {U : L → Type} [DecidableEq L]
    [∀ v, Inhabited (X v)] (I : Betweenness s t) (M : Mech (r + s + t) X L U)
    (tv : Fin t → ∀ v, X v) (zero one : ∀ v, X v) (u : ∀ l, U l) : Prop :=
  ∀ i, Gadget M selSet (tv i) zero one (elemV (I.x i)) (elemV (I.y i)) (elemV (I.z i)) (auxV i) u

theorem key_lt {a b ra rb s : ℕ} (ha : a < s) (h : ra < rb) : a + ra * s < b + rb * s := by
  have h1 : (ra + 1) * s ≤ rb * s := Nat.mul_le_mul_right s h
  rw [Nat.succ_mul] at h1
  generalize ra * s = A at h1 ⊢
  generalize rb * s = B at h1 ⊢
  omega

/-- **Unsatisfiable instances give a structural zero.**  If `ε_𝕀` holds at some exogenous value
of a recursive SCM, on any domains where `0 ≠ 1`, the ranks of the element variables order them
so that every triple is satisfied. -/
theorem satisfiable_of_event {X : Fin (r + s + t) → Type} {L : Type} {U : L → Type}
    [DecidableEq L] [∀ v, Inhabited (X v)] (I : Betweenness s t) (M : Mech (r + s + t) X L U)
    {tv : Fin t → ∀ v, X v} {zero one : ∀ v, X v} (hzo : ∀ v, zero v ≠ one v) {u : ∀ l, U l}
    (h : Event I M tv zero one u) : I.Satisfiable := by
  refine ⟨fun a => a.1 + M.rank (elemV a) * s, fun a b hab => ?_, fun i => ?_⟩
  · have ha := a.isLt
    have hb := b.isLt
    have h1 : (a.1 + M.rank (elemV a) * s) % s = a.1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    have h2 : (b.1 + M.rank (elemV b) * s) % s = b.1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    apply Fin.ext
    rw [← h1, ← h2]
    exact congrArg (· % s) hab
  · obtain ⟨dxy, dyz, dxz⟩ := I.distinct i
    have hT : elemV (I.x i) ∉ (selSet : Finset (Fin (r + s + t))) ∧
        elemV (I.y i) ∉ (selSet : Finset (Fin (r + s + t))) ∧
        elemV (I.z i) ∉ (selSet : Finset (Fin (r + s + t))) ∧ auxV i ∉ (selSet : Finset (Fin (r + s + t))) :=
      ⟨elemV_not_sel _, elemV_not_sel _, elemV_not_sel _, auxV_not_sel _⟩
    rcases gadget_between M hzo (elemV_ne dxy) (elemV_ne dyz.symm) (elemV_ne dxz)
        (auxV_ne_elemV _ _) (auxV_ne_elemV _ _) (auxV_ne_elemV _ _) hT (h i) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨key_lt (I.x i).isLt (M.rank_lt_of_ancAvoid h1 (elemV_ne dxy)),
        key_lt (I.y i).isLt (M.rank_lt_of_ancAvoid h2 (elemV_ne dyz))⟩
    · exact Or.inr ⟨key_lt (I.z i).isLt (M.rank_lt_of_ancAvoid h1 (elemV_ne dyz.symm)),
        key_lt (I.y i).isLt (M.rank_lt_of_ancAvoid h2 (elemV_ne dxy.symm))⟩

end Layout

/-! ## A satisfying order gives a positive compatible SCM -/

section Positive

variable {r s t : ℕ} (I : Betweenness s t) (ρ : Fin s → ℕ) (code : Fin t → Fin r → Bool)

/-- The earlier and the later endpoint of triple `i` in the order `ρ`. -/
def low (i : Fin t) : Fin s := if ρ (I.x i) < ρ (I.z i) then I.x i else I.z i
def high (i : Fin t) : Fin s := if ρ (I.x i) < ρ (I.z i) then I.z i else I.x i

theorem low_high (i : Fin t) :
    (low I ρ i = I.x i ∧ high I ρ i = I.z i) ∨ (low I ρ i = I.z i ∧ high I ρ i = I.x i) := by
  unfold low high
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem low_lt (hsat : ∀ i, I.Between ρ i) (i : Fin t) :
    ρ (low I ρ i) < ρ (I.y i) ∧ ρ (I.y i) < ρ (high I ρ i) := by
  unfold low high
  rcases hsat i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs with h <;> omega

/-- The position of element `a` in the order `ρ`. -/
def rk (a : Fin s) : ℕ := (Finset.univ.filter fun b => ρ b < ρ a).card

theorem rk_lt_of {a b : Fin s} (h : ρ a < ρ b) : rk ρ a < rk ρ b := by
  apply Finset.card_lt_card
  refine ⟨fun c hc => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    omega
  · have ha : a ∈ Finset.univ.filter fun c => ρ c < ρ b := by simp [h]
    have := hsub ha
    simp at this

theorem rk_lt (a : Fin s) : rk ρ a < s := by
  have hss : (Finset.univ.filter fun b => ρ b < ρ a) ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun e => ?_⟩
    have ha := Finset.mem_univ a
    rw [← e] at ha
    simp at ha
  simpa [rk] using Finset.card_lt_card hss

theorem rk_inj (hρ : Function.Injective ρ) {a b : Fin s} (h : rk ρ a = rk ρ b) : a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (fun e => hne (hρ e)) with hl | hl
  · exact absurd h (Nat.ne_of_lt (rk_lt_of ρ hl))
  · exact absurd h (Nat.ne_of_gt (rk_lt_of ρ hl))

/-- The position of a variable: selectors, then elements in the order `ρ`, then the `W_i`. -/
def key (v : Fin (r + s + t)) : ℕ :=
  if h0 : v.1 < r then v.1 else if h : v.1 < r + s then r + rk ρ ⟨v.1 - r, by omega⟩ else v.1

theorem key_sel (k : Fin r) : key ρ (selV k : Fin (r + s + t)) = k.1 := by
  have h0 : (selV k : Fin (r + s + t)).1 < r := k.isLt
  unfold key
  rw [dif_pos h0]
  rfl

theorem key_elem (a : Fin s) : key ρ (elemV a : Fin (r + s + t)) = r + rk ρ a := by
  have ha := a.isLt
  have h0 : ¬ ((elemV a : Fin (r + s + t)).1 < r) := by
    show ¬ (r + a.1 < r)
    omega
  have h1 : (elemV a : Fin (r + s + t)).1 < r + s := by
    show r + a.1 < r + s
    omega
  unfold key
  rw [dif_neg h0, dif_pos h1]
  congr 2
  apply Fin.ext
  show r + a.1 - r = a.1
  omega

theorem key_aux (i : Fin t) : key ρ (auxV i : Fin (r + s + t)) = r + s + i.1 := by
  have h0 : ¬ ((auxV i : Fin (r + s + t)).1 < r) := by
    show ¬ (r + s + i.1 < r)
    omega
  have h1 : ¬ ((auxV i : Fin (r + s + t)).1 < r + s) := by
    show ¬ (r + s + i.1 < r + s)
    omega
  unfold key
  rw [dif_neg h0, dif_neg h1]
  rfl

theorem key_cases (v : Fin (r + s + t)) :
    (v.1 < r ∧ key ρ v = v.1) ∨ (∃ a : Fin s, v = elemV a) ∨ (r + s ≤ v.1 ∧ key ρ v = v.1) := by
  by_cases h0 : v.1 < r
  · exact Or.inl ⟨h0, by unfold key; rw [dif_pos h0]⟩
  · by_cases h1 : v.1 < r + s
    · refine Or.inr (Or.inl ⟨⟨v.1 - r, by omega⟩, Fin.ext ?_⟩)
      show v.1 = r + (v.1 - r)
      omega
    · exact Or.inr (Or.inr ⟨by omega, by unfold key; rw [dif_neg h0, dif_neg h1]⟩)

theorem key_ge {v : Fin (r + s + t)} (hv : ¬ v.1 < r) : r ≤ key ρ v := by
  rcases key_cases ρ v with ⟨h, _⟩ | ⟨a, rfl⟩ | ⟨h, e⟩
  · exact absurd h hv
  · rw [key_elem]
    omega
  · omega

theorem key_injective (hρ : Function.Injective ρ) :
    Function.Injective (key ρ : Fin (r + s + t) → ℕ) := by
  intro v w h
  rcases key_cases ρ v with ⟨hv, ev⟩ | ⟨a, rfl⟩ | ⟨hv, ev⟩ <;>
    rcases key_cases ρ w with ⟨hw, ew⟩ | ⟨b, rfl⟩ | ⟨hw, ew⟩
  · exact Fin.ext (by omega)
  · rw [key_elem] at h
    exfalso
    omega
  · exfalso
    omega
  · rw [key_elem] at h
    exfalso
    omega
  · rw [key_elem, key_elem] at h
    rw [rk_inj ρ hρ (by omega : rk ρ a = rk ρ b)]
  · rw [key_elem] at h
    have := rk_lt ρ a
    exfalso
    omega
  · exfalso
    omega
  · rw [key_elem] at h
    have := rk_lt ρ b
    exfalso
    omega
  · exact Fin.ext (by omega)

/-- The selected triple: the one whose code the selectors carry. -/
noncomputable def activeOf (sv : Fin r → Bool) : Option (Fin t) := by
  classical
  exact if h : ∃ i, code i = sv then some (Classical.choose h) else none

theorem activeOf_code (hcode : Function.Injective code) (i : Fin t) :
    activeOf code (code i) = some i := by
  have h : ∃ j, code j = code i := ⟨i, rfl⟩
  unfold activeOf
  rw [dif_pos h]
  exact congrArg some (hcode (Classical.choose_spec h))

/-- The deterministic equations of the proof: under the code of triple `i`, `l ← 0`, `y ← l`,
`h ← y`, `w ← ¬h` for its earlier endpoint `l`, middle element `y`, later endpoint `h` and
auxiliary variable `w`; every other value is `false`. -/
noncomputable def zeta (v : Fin (r + s + t)) (z : Fin (r + s + t) → Bool) : Bool :=
  match activeOf code (fun k => z (selV k)) with
  | none => false
  | some i =>
    if v = elemV (I.y i) then z (elemV (low I ρ i))
    else if v = elemV (high I ρ i) then z (elemV (I.y i))
    else if v = auxV i then !z (elemV (high I ρ i))
    else false

theorem zeta_of_active {z : Fin (r + s + t) → Bool} {i : Fin t}
    (ha : activeOf code (fun k => z (selV k)) = some i) (v : Fin (r + s + t)) :
    zeta I ρ code v z = if v = elemV (I.y i) then z (elemV (low I ρ i))
      else if v = elemV (high I ρ i) then z (elemV (I.y i))
      else if v = auxV i then !z (elemV (high I ρ i)) else false := by
  unfold zeta
  rw [ha]

theorem zeta_sel {v : Fin (r + s + t)} (hv : v.1 < r) (z : Fin (r + s + t) → Bool) :
    zeta I ρ code v z = false := by
  unfold zeta
  cases activeOf code (fun k => z (selV k)) with
  | none => rfl
  | some i =>
    dsimp only
    have h1 : v ≠ elemV (I.y i) := fun e => by
      have := congrArg Fin.val e
      dsimp [elemV] at this
      omega
    have h2 : v ≠ elemV (high I ρ i) := fun e => by
      have := congrArg Fin.val e
      dsimp [elemV] at this
      omega
    have h3 : v ≠ auxV i := fun e => by
      have := congrArg Fin.val e
      dsimp [auxV] at this
      omega
    rw [if_neg h1, if_neg h2, if_neg h3]

/-- The equations read only earlier variables. -/
theorem zeta_congr (hsat : ∀ i, I.Between ρ i) (v : Fin (r + s + t))
    {z z' : Fin (r + s + t) → Bool} (h : ∀ w, key ρ w < key ρ v → z w = z' w) :
    zeta I ρ code v z = zeta I ρ code v z' := by
  by_cases hv : v.1 < r
  · rw [zeta_sel I ρ code hv, zeta_sel I ρ code hv]
  · have hsel : (fun k => z (selV k)) = (fun k => z' (selV k)) := funext fun k => h _ (by
      rw [key_sel]
      have := key_ge ρ hv
      have := k.isLt
      omega)
    unfold zeta
    rw [hsel]
    cases activeOf code (fun k => z' (selV k)) with
    | none => rfl
    | some i =>
      dsimp only
      have hl := low_lt I ρ hsat i
      split_ifs with h1 h2 h3
      · refine h _ ?_
        rw [h1, key_elem, key_elem]
        have := rk_lt_of ρ hl.1
        omega
      · refine h _ ?_
        rw [h2, key_elem, key_elem]
        have := rk_lt_of ρ hl.2
        omega
      · rw [h _ ?_]
        rw [h3, key_elem, key_aux]
        have := rk_lt ρ (high I ρ i)
        omega
      · rfl

variable (hρ : Function.Injective ρ) (hsat : ∀ i, I.Between ρ i)

/-- The complete DAG along the positions. -/
def posDAG : ADMG (r + s + t) := keyDAG (key ρ)

/-- The deterministic SCM of the equations `zeta` on the complete DAG. -/
noncomputable def zmech : Mech (r + s + t) (fun _ => Bool) (Roots (r + s + t)) (fun _ => Unit) :=
  Mech.ofADMG (posDAG (r := r) (t := t) ρ) (keyDAG_wf _) (fun v z _ => zeta I ρ code v z)
    (fun v z z' _ h => zeta_congr I ρ code hsat v fun w hw => h w (by simp [posDAG, keyDAG, hw]))
    (fun _ _ _ _ _ => rfl)

/-- The random-function exogenous value that carries the equations `zeta`. -/
noncomputable def zRoot : ∀ l, RootU (posDAG ρ) (fun _ : Fin (r + s + t) => Bool) l
  | .inl v => show ((j : PaT (posDAG ρ) v) → Bool) → Bool from fun a =>
      zeta I ρ code v fun w => if h : (posDAG ρ).dir w v = true then a ⟨w, h⟩ else false
  | .inr _ => show Unit from ()

theorem resp_eq_of_f {N : ℕ} {X : Fin N → Type} [∀ v, Inhabited (X v)] {L₁ L₂ : Type}
    {U₁ : L₁ → Type} {U₂ : L₂ → Type} [DecidableEq L₁] [DecidableEq L₂] (M₁ : Mech N X L₁ U₁) (M₂ : Mech N X L₂ U₂)
    {u₁ : ∀ l, U₁ l} {u₂ : ∀ l, U₂ l} (hf : ∀ v z, M₁.f v z u₁ = M₂.f v z u₂)
    (S : Finset (Fin N)) (x : ∀ v, X v) : M₁.resp S x u₁ = M₂.resp S x u₂ := by
  symm
  apply M₁.eq_resp
  intro v
  rw [M₂.resp_spec S x u₂ v, hf]

theorem rf_resp_zRoot (S : Finset (Fin (r + s + t))) (x : Fin (r + s + t) → Bool) :
    (rfSCM (X := fun _ => Bool) (posDAG (r := r) (t := t) ρ) (keyDAG_wf _)).toMech.resp S x (zRoot I ρ code) =
      (zmech I ρ code hsat).resp S x (fun _ => ()) := by
  apply resp_eq_of_f
  intro v z
  show zeta I ρ code v (fun w => if h : (posDAG ρ).dir w v = true then z w else false) =
    zeta I ρ code v z
  apply zeta_congr I ρ code hsat v
  intro w hw
  have hd : (posDAG ρ).dir w v = true := by simp [posDAG, keyDAG, hw]
  show (if h : (posDAG ρ).dir w v = true then z w else false) = z w
  rw [dif_pos hd]

variable (hcode : Function.Injective code)
include hcode

theorem zresp {S : Finset (Fin (r + s + t))} {x : Fin (r + s + t) → Bool} {v : Fin (r + s + t)}
    (hv : v ∉ S) : (zmech I ρ code hsat).resp S x (fun _ => ()) v =
      zeta I ρ code v ((zmech I ρ code hsat).resp S x (fun _ => ())) :=
  Mech.resp_of_not_mem hv

theorem zactive {i : Fin t} {S : Finset (Fin (r + s + t))} {x : Fin (r + s + t) → Bool}
    (hS : selSet ⊆ S) (hx : ∀ k, x (selV k) = code i k) :
    activeOf code (fun k => (zmech I ρ code hsat).resp S x (fun _ => ()) (selV k)) = some i := by
  have e : (fun k => (zmech I ρ code hsat).resp S x (fun _ => ()) (selV k)) = code i :=
    funext fun k => by rw [Mech.resp_of_mem (hS (selV_mem k)), hx k]
  rw [e, activeOf_code code hcode i]

/-- The four evaluations used by the six requirements. -/
theorem eval_y {i : Fin t} {S : Finset (Fin (r + s + t))} {x : Fin (r + s + t) → Bool}
    (hS : selSet ⊆ S) (hx : ∀ k, x (selV k) = code i k) (hy : elemV (I.y i) ∉ S) :
    (zmech I ρ code hsat).resp S x (fun _ => ()) (elemV (I.y i)) =
      (zmech I ρ code hsat).resp S x (fun _ => ()) (elemV (low I ρ i)) := by
  rw [zresp I ρ code hsat hcode hy, zeta_of_active I ρ code (zactive I ρ code hsat hcode hS hx),
    if_pos rfl]

theorem eval_high {i : Fin t} {S : Finset (Fin (r + s + t))} {x : Fin (r + s + t) → Bool}
    (hS : selSet ⊆ S) (hx : ∀ k, x (selV k) = code i k) (hh : elemV (high I ρ i) ∉ S) :
    (zmech I ρ code hsat).resp S x (fun _ => ()) (elemV (high I ρ i)) =
      (zmech I ρ code hsat).resp S x (fun _ => ()) (elemV (I.y i)) := by
  have hne : (elemV (high I ρ i) : Fin (r + s + t)) ≠ elemV (I.y i) := by
    apply elemV_ne
    obtain ⟨dxy, dyz, _⟩ := I.distinct i
    rcases low_high I ρ i with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact dyz.symm
    · exact dxy
  rw [zresp I ρ code hsat hcode hh, zeta_of_active I ρ code (zactive I ρ code hsat hcode hS hx),
    if_neg hne, if_pos rfl]

theorem eval_aux {i : Fin t} {S : Finset (Fin (r + s + t))} {x : Fin (r + s + t) → Bool}
    (hS : selSet ⊆ S) (hx : ∀ k, x (selV k) = code i k) (hw : auxV i ∉ S) :
    (zmech I ρ code hsat).resp S x (fun _ => ()) (auxV i) =
      !(zmech I ρ code hsat).resp S x (fun _ => ()) (elemV (high I ρ i)) := by
  rw [zresp I ρ code hsat hcode hw, zeta_of_active I ρ code (zactive I ρ code hsat hcode hS hx),
    if_neg (auxV_ne_elemV _ _), if_neg (auxV_ne_elemV _ _), if_pos rfl]

theorem eval_low {i : Fin t} {S : Finset (Fin (r + s + t))} {x : Fin (r + s + t) → Bool}
    (hS : selSet ⊆ S) (hx : ∀ k, x (selV k) = code i k) (hl : elemV (low I ρ i) ∉ S) :
    (zmech I ρ code hsat).resp S x (fun _ => ()) (elemV (low I ρ i)) = false := by
  obtain ⟨dxy, dyz, dxz⟩ := I.distinct i
  have h1 : (elemV (low I ρ i) : Fin (r + s + t)) ≠ elemV (I.y i) := by
    apply elemV_ne
    rcases low_high I ρ i with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    · exact dxy
    · exact dyz.symm
  have h2 : (elemV (low I ρ i) : Fin (r + s + t)) ≠ elemV (high I ρ i) := by
    apply elemV_ne
    rcases low_high I ρ i with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
    · exact dxz
    · exact dxz.symm
  rw [zresp I ρ code hsat hcode hl, zeta_of_active I ρ code (zactive I ρ code hsat hcode hS hx),
    if_neg h1, if_neg h2, if_neg (Ne.symm (auxV_ne_elemV _ _))]

/-- The deterministic equations satisfy `ε_𝕀`. -/
theorem zmech_event :
    Event I (zmech I ρ code hsat) (fun i => selVal code i) (fun _ => false) (fun _ => true)
      (fun _ => ()) := by
  intro i
  obtain ⟨dxy, dyz, dxz⟩ := I.distinct i
  have sub2 : (selSet : Finset (Fin (r + s + t))) ⊆
      insert (elemV (I.x i)) (insert (elemV (I.z i)) selSet) :=
    fun v hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)
  have sub1 : (selSet : Finset (Fin (r + s + t))) ⊆ insert (elemV (I.y i)) selSet :=
    fun v hv => Finset.mem_insert_of_mem hv
  have sub3 : (selSet : Finset (Fin (r + s + t))) ⊆
      insert (elemV (I.y i)) (insert (elemV (I.x i)) (insert (elemV (I.z i)) selSet)) :=
    fun v hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv))
  have yNot2 : elemV (I.y i) ∉ (insert (elemV (I.x i)) (insert (elemV (I.z i)) selSet) :
      Finset (Fin (r + s + t))) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨elemV_ne dxy.symm, elemV_ne dyz, elemV_not_sel _⟩
  have lowIn : elemV (low I ρ i) ∈ (insert (elemV (I.x i)) (insert (elemV (I.z i)) selSet) :
      Finset (Fin (r + s + t))) := by
    rcases low_high I ρ i with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> simp
  have awayY : ∀ a : Fin s, a ≠ I.y i → elemV a ∉ (insert (elemV (I.y i)) selSet :
      Finset (Fin (r + s + t))) := by
    intro a ha
    simp only [Finset.mem_insert, not_or]
    exact ⟨elemV_ne ha, elemV_not_sel _⟩
  have highY : high I ρ i ≠ I.y i := by
    rcases low_high I ρ i with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact dyz.symm
    · exact dxy
  have lowY : low I ρ i ≠ I.y i := by
    rcases low_high I ρ i with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    · exact dxy
    · exact dyz.symm
  have auxNot1 : auxV i ∉ (insert (elemV (I.y i)) selSet : Finset (Fin (r + s + t))) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨auxV_ne_elemV _ _, auxV_not_sel _⟩
  have auxNot3 : auxV i ∉ (insert (elemV (I.y i)) (insert (elemV (I.x i))
      (insert (elemV (I.z i)) selSet)) : Finset (Fin (r + s + t))) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨auxV_ne_elemV _ _, auxV_ne_elemV _ _, auxV_ne_elemV _ _, auxV_not_sel _⟩
  have hx2 : ∀ val : Bool, ∀ k, (fun v => if v = elemV (I.x i) ∨ v = elemV (I.z i) then val
      else selVal code i v) (selV k : Fin (r + s + t)) = code i k := by
    intro val k
    simp [selVal_selV, selV_ne_elemV]
  have hx1 : ∀ val : Bool, ∀ k, (fun v => if v = elemV (I.y i) then val
      else selVal code i v) (selV k : Fin (r + s + t)) = code i k := by
    intro val k
    simp [selVal_selV, selV_ne_elemV]
  have hx3 : ∀ k, (fun v => if v = elemV (I.y i) then true
      else if v = elemV (I.x i) ∨ v = elemV (I.z i) then false else selVal code i v)
        (selV k : Fin (r + s + t)) = code i k := by
    intro k
    simp [selVal_selV, selV_ne_elemV]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `Y_{t, X=0, Z=0} = 0`
    show (zmech I ρ code hsat).resp (insert (elemV (I.x i)) (insert (elemV (I.z i)) selSet))
        (fun v => if v = elemV (I.x i) ∨ v = elemV (I.z i) then false else selVal code i v)
        (fun _ => ()) (elemV (I.y i)) = false
    rw [eval_y I ρ code hsat hcode sub2 (hx2 false) yNot2, Mech.resp_of_mem lowIn]
    rcases low_high I ρ i with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> simp
  · -- `Y_{t, X=1, Z=1} = 1`
    show (zmech I ρ code hsat).resp (insert (elemV (I.x i)) (insert (elemV (I.z i)) selSet))
        (fun v => if v = elemV (I.x i) ∨ v = elemV (I.z i) then true else selVal code i v)
        (fun _ => ()) (elemV (I.y i)) = true
    rw [eval_y I ρ code hsat hcode sub2 (hx2 true) yNot2, Mech.resp_of_mem lowIn]
    rcases low_high I ρ i with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> simp
  · -- `X_{t, Y=0} = 0`
    show (zmech I ρ code hsat).resp (insert (elemV (I.y i)) selSet)
        (fun v => if v = elemV (I.y i) then false else selVal code i v)
        (fun _ => ()) (elemV (I.x i)) = false
    rcases low_high I ρ i with ⟨e, _⟩ | ⟨_, e⟩
    · rw [← e, eval_low I ρ code hsat hcode sub1 (hx1 false) (awayY _ lowY)]
    · rw [← e, eval_high I ρ code hsat hcode sub1 (hx1 false) (awayY _ highY),
        Mech.resp_of_mem (Finset.mem_insert_self _ _)]
      simp
  · -- `Z_{t, Y=0} = 0`
    show (zmech I ρ code hsat).resp (insert (elemV (I.y i)) selSet)
        (fun v => if v = elemV (I.y i) then false else selVal code i v)
        (fun _ => ()) (elemV (I.z i)) = false
    rcases low_high I ρ i with ⟨_, e⟩ | ⟨e, _⟩
    · rw [← e, eval_high I ρ code hsat hcode sub1 (hx1 false) (awayY _ highY),
        Mech.resp_of_mem (Finset.mem_insert_self _ _)]
      simp
    · rw [← e, eval_low I ρ code hsat hcode sub1 (hx1 false) (awayY _ lowY)]
  · -- `W_{t, Y=1} = 0`
    show (zmech I ρ code hsat).resp (insert (elemV (I.y i)) selSet)
        (fun v => if v = elemV (I.y i) then true else selVal code i v)
        (fun _ => ()) (auxV i) = false
    rw [eval_aux I ρ code hsat hcode sub1 (hx1 true) auxNot1,
      eval_high I ρ code hsat hcode sub1 (hx1 true) (awayY _ highY),
      Mech.resp_of_mem (Finset.mem_insert_self _ _)]
    simp
  · -- `W_{t, Y=1, X=0, Z=0} = 1`
    show (zmech I ρ code hsat).resp
        (insert (elemV (I.y i)) (insert (elemV (I.x i)) (insert (elemV (I.z i)) selSet)))
        (fun v => if v = elemV (I.y i) then true
          else if v = elemV (I.x i) ∨ v = elemV (I.z i) then false else selVal code i v)
        (fun _ => ()) (auxV i) = true
    have highIn : elemV (high I ρ i) ∈ (insert (elemV (I.y i)) (insert (elemV (I.x i))
        (insert (elemV (I.z i)) selSet)) : Finset (Fin (r + s + t))) := by
      rcases low_high I ρ i with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> simp
    rw [eval_aux I ρ code hsat hcode sub3 hx3 auxNot3, Mech.resp_of_mem highIn]
    rcases low_high I ρ i with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
    · simp [elemV_ne dyz.symm]
    · simp [elemV_ne dxy]

include hρ hsat in
/-- **Satisfiable instances give positive probability.**  The random-function SCM on the
complete DAG along a satisfying order is compatible with the all-circle PAG, has a positive
observational distribution, and gives `ε_𝕀` positive probability. -/
theorem event_positive :
    (rfSCM (X := fun _ => Bool) (posDAG (r := r) (t := t) ρ) (keyDAG_wf _)).toMech.CompatPAG
        (keyDAG (fwdKey (N := r + s + t))) ∧
      (∀ v, 0 < @SCM.P _ _ _ _ _ _ _ (rfSCM (X := fun _ => Bool) (posDAG (r := r) (t := t) ρ) (keyDAG_wf _))
        (fun u => (rfSCM (X := fun _ => Bool) (posDAG (r := r) (t := t) ρ) (keyDAG_wf _)).toMech.resp ∅ v u = v)
        (Classical.decPred _)) ∧
      0 < @SCM.P _ _ _ _ _ _ _ (rfSCM (X := fun _ => Bool) (posDAG (r := r) (t := t) ρ) (keyDAG_wf _))
        (fun u => Event I (rfSCM (X := fun _ => Bool) (posDAG (r := r) (t := t) ρ) (keyDAG_wf _)).toMech
          (fun i => selVal code i) (fun _ => false) (fun _ => true) u) (Classical.decPred _) := by
  have hkey := key_injective (r := r) (t := t) ρ hρ
  refine ⟨rf_compat _ _ ?_, rf_observational_pos _ _, ?_⟩
  · show MEC (keyDAG fwdKey) (keyDAG (key ρ : Fin (r + s + t) → ℕ)).mag
    rw [ADMG.mag_self (keyDAG_isMAG hkey)]
    exact keyDAG_mec fwdKey_injective hkey
  · refine P_pos _ (rf_prob_pos _ _) _ (u₀ := zRoot I ρ code) ?_
    intro i
    have h := zmech_event I ρ code hsat hcode i
    unfold Gadget at h ⊢
    simp only [rf_resp_zRoot I ρ code hsat]
    exact h

end Positive

/-- **Correctness of the reduction** (Proposition `prop: hardness of structural zero detection`,
Boolean domains): with distinct selector codes, `P(ε_𝕀) = 0` in every SCM compatible with the
all-circle PAG exactly when the betweenness instance is unsatisfiable. -/
theorem reduction_correct {r s t : ℕ} (I : Betweenness s t) (code : Fin t → Fin r → Bool)
    (hcode : Function.Injective code) :
    (∀ (L : Type) (U : L → Type) [Fintype L] [DecidableEq L] [∀ l, Fintype (U l)]
        (S : SCM (r + s + t) (fun _ => Bool) L U),
        S.toMech.CompatPAG (keyDAG (fwdKey (N := r + s + t))) →
        @SCM.P _ _ _ _ _ _ _ S (fun u => Event I S.toMech (fun i => selVal code i)
          (fun _ => false) (fun _ => true) u) (Classical.decPred _) = 0) ↔
      ¬ I.Satisfiable := by
  constructor
  · rintro allZero ⟨ρ, hρ, hsat⟩
    have pos := (event_positive I ρ code hρ hsat hcode).2.2
    exact absurd (allZero _ _ _ ((event_positive I ρ code hρ hsat hcode).1)) (ne_of_gt pos)
  · intro unsat L U _ _ _ S _
    unfold SCM.P
    refine Finset.sum_eq_zero fun u _ => if_neg fun h => unsat ?_
    exact satisfiable_of_event I S.toMech (fun _ => Bool.false_ne_true) h

/-- The hypotheses of `reduction_correct` hold: one triple, the code `true` on one selector. -/
theorem reduction_witness :
    Function.Injective (fun _ : Fin 1 => fun _ : Fin 1 => true) ∧
      IsPAG (allCircles (1 + 3 + 1)) (keyDAG (fwdKey (N := 1 + 3 + 1))) :=
  ⟨fun a b _ => Subsingleton.elim a b, isPAG_allCircles⟩

/-- One triple `⟨0, 1, 2⟩`. -/
def oneTriple : Betweenness 3 1 :=
  ⟨fun _ => 0, fun _ => 1, fun _ => 2, fun _ => ⟨by decide, by decide, by decide⟩⟩

/-- A satisfiable instance (the hypotheses of `event_positive` hold). -/
theorem oneTriple_satisfiable : oneTriple.Satisfiable :=
  ⟨fun a => a.1, Fin.val_injective, fun _ =>
    Or.inl ⟨show ((0 : Fin 3) : ℕ) < ((1 : Fin 3) : ℕ) by decide,
      show ((1 : Fin 3) : ℕ) < ((2 : Fin 3) : ℕ) by decide⟩⟩

end Mec.CtfMec.Reduction
