import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.Tools

set_option linter.unusedSectionVars false

/-!
# Bucket prefixes are ancestral (Section 3.3, before Theorem 1)

Section 3.3 orders the buckets of `T` as `B₁ ≺ ⋯ ≺ B_k` "so that every edge between different
buckets has an arrowhead at its endpoint in the later bucket" and asserts, without proof, that
"the sets `H^{≤ i}` are ancestral in every compatible `G[T]`".  We prove the statement for any
index function `β` with that arrowhead property: every directed edge of a compatible causal
diagram goes from a smaller to a larger or equal index, so every directed path does, and each
prefix `{v | β v ≤ i}` is closed under ancestors (in `G`, hence in `G[T]`).
-/

open Finset

namespace Mec.CtfMec

open Mec

variable {n : ℕ} {P : PMG n} {M0 : ADMG n} {X : Fin n → Type} {L : Type} {U : L → Type}
  [DecidableEq L]

/-- Every directed edge of a compatible causal diagram goes forward in the bucket order. -/
theorem dir_edge_forward (hP : IsPAG P M0) {M : Mech n X L U} (hc : M.CompatPAG M0)
    (β : Fin n → ℕ) (hβ : ∀ a b, P.adj a b = true → β a < β b → P.m a b = some .arrow)
    {a b : Fin n} (h : a ∈ M.pa b) : β a ≤ β b := by
  by_contra hlt
  push_neg at hlt
  have hpd : P.possDir a b = true := M.possDir_of_mem_pa hP hc h
  unfold PMG.possDir at hpd
  rw [decide_eq_true_iff] at hpd
  obtain ⟨hab, hba, -⟩ := hpd
  have hadj : P.adj b a = true := by
    have h1 : P.adj a b = true := hab
    rw [hP.adj hc a b] at h1
    rw [hP.adj hc b a, hc.1.wf.adj_comm]
    exact h1
  exact hba (hβ b a hadj hlt)

/-- Directed paths of a compatible causal diagram go forward in the bucket order. -/
theorem anc_forward (hP : IsPAG P M0) {M : Mech n X L U} (hc : M.CompatPAG M0)
    (β : Fin n → ℕ) (hβ : ∀ a b, P.adj a b = true → β a < β b → P.m a b = some .arrow)
    {D : Finset (Fin n)} {v w : Fin n} (h : M.diag.AncAvoid D v w) : β v ≤ β w := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact le_trans ih (dir_edge_forward hP hc β hβ ((M.diag_dir).mp hbc.1))

/-- Each prefix `H^{≤ i} = {v ∈ T | β v ≤ i}` is ancestral: an ancestor in `T` of a vertex of the
prefix (by a directed path inside `T`) lies in the prefix. -/
theorem prefix_ancestral (hP : IsPAG P M0) {M : Mech n X L U} (hc : M.CompatPAG M0)
    (β : Fin n → ℕ) (hβ : ∀ a b, P.adj a b = true → β a < β b → P.m a b = some .arrow)
    (T : Finset (Fin n)) (i : ℕ) {v w : Fin n} (hw : w ∈ T ∧ β w ≤ i)
    (hvw : M.diag.AncAvoid (Finset.univ \ T) v w) : β v ≤ i :=
  le_trans (anc_forward hP hc β hβ hvw) hw.2

end Mec.CtfMec
