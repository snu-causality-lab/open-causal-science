import MecLean.Common.PAG

set_option linter.unusedSectionVars false

/-!
# Enumerating the MAGs of a skeleton

A Markov equivalence class is contained in the set of orientations of its skeleton that create no
new unshielded collider (`MEC.exists_orient`).  For a small skeleton this superset is a finite
list (`allOrient E`), so a property of every MAG in the class can be checked by `decide` over the
list.  Membership of the class itself is not decided this way; only the superset is used.
-/

open Finset

namespace Mec

variable {n : ℕ}

/-- An orientation of listed edges: code `0` is `u → v`, `1` is `v → u`, `2` is `u ↔ v`. -/
def orientL (L : List ((Fin n × Fin n) × Fin 3)) : ADMG n where
  dir i j := L.any (fun p => decide ((p.1 = (i, j) ∧ p.2 = 0) ∨ (p.1 = (j, i) ∧ p.2 = 1)))
  bi i j := L.any (fun p => decide ((p.1 = (i, j) ∨ p.1 = (j, i)) ∧ p.2 = 2))

/-- All orientations of the edge list `E`. -/
def allOrient : List (Fin n × Fin n) → List (List ((Fin n × Fin n) × Fin 3))
  | [] => [[]]
  | e :: E => (allOrient E).flatMap (fun L => [(e, 0) :: L, (e, 1) :: L, (e, 2) :: L])

theorem map_mem_allOrient (f : Fin n × Fin n → Fin 3) :
    ∀ E : List (Fin n × Fin n), E.map (fun e => (e, f e)) ∈ allOrient E
  | [] => by simp [allOrient]
  | e :: E => by
    simp only [List.map_cons, allOrient, List.mem_flatMap]
    refine ⟨E.map (fun e => (e, f e)), map_mem_allOrient f E, ?_⟩
    have h3 : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
    rcases h3 (f e) with h | h | h <;> simp [h]

/-- The code of `M` on the listed edge `e`. -/
def codeOf (M : ADMG n) (e : Fin n × Fin n) : Fin 3 :=
  if M.dir e.1 e.2 then 0 else if M.dir e.2 e.1 then 1 else 2

/-- Every simple well-formed ADMG with the adjacencies of `E` is an orientation of `E`. -/
theorem eq_orientL (E : List (Fin n × Fin n)) {M : ADMG n} (hM : M.WF) (hS : M.Simple)
    (hadj : ∀ i j, M.adj i j = true ↔ (i, j) ∈ E ∨ (j, i) ∈ E) :
    M = orientL (E.map (fun e => (e, codeOf M e))) := by
  rw [ADMG.ext_iff']
  constructor
  · funext i j
    simp only [orientL, List.any_map]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    constructor
    · intro hij
      have hadj' : M.adj i j = true := by simp [ADMG.adj, hij]
      rcases (hadj i j).mp hadj' with he | he
      · exact ⟨(i, j), he, by simp [codeOf, hij]⟩
      · have hji : M.dir j i = false := (hS i j hij).1
        exact ⟨(j, i), he, by simp [codeOf, hij, hji]⟩
    · rintro ⟨e, -, he⟩
      simp only [Function.comp, decide_eq_true_eq] at he
      rcases he with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
      · simp only [codeOf] at hc
        split_ifs at hc with h1 h2
        · exact h1
        · exact absurd hc (by decide)
        · exact absurd hc (by decide)
      · simp only [codeOf] at hc
        split_ifs at hc with h1 h2
        · exact absurd hc (by decide)
        · exact h2
        · exact absurd hc (by decide)
  · funext i j
    simp only [orientL, List.any_map]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    constructor
    · intro hb
      have hij : M.dir i j = false := by
        by_contra h
        simp only [Bool.not_eq_false] at h
        have := (hS i j h).2
        rw [hb] at this
        simp at this
      have hji : M.dir j i = false := by
        by_contra h
        simp only [Bool.not_eq_false] at h
        have := (hS j i h).2
        rw [hM.bi_symm, hb] at this
        simp at this
      have hadj' : M.adj i j = true := by simp [ADMG.adj, hb]
      rcases (hadj i j).mp hadj' with he | he
      · exact ⟨(i, j), he, by simp [codeOf, hij, hji]⟩
      · exact ⟨(j, i), he, by simp [codeOf, hij, hji]⟩
    · rintro ⟨e, he, hc⟩
      simp only [Function.comp, decide_eq_true_eq] at hc
      obtain ⟨hpair, hc⟩ := hc
      have hadj' : M.adj e.1 e.2 = true := (hadj e.1 e.2).mpr (Or.inl (by simpa using he))
      unfold codeOf at hc
      split_ifs at hc with h1 h2
      · simp at hc
      · simp at hc
      · have hb : M.bi e.1 e.2 = true := by
          simp only [ADMG.adj, Bool.or_eq_true] at hadj'
          simp only [Bool.not_eq_true] at h1 h2
          rcases hadj' with (h | h) | h
          · rw [h1] at h; exact absurd h (by simp)
          · rw [h2] at h; exact absurd h (by simp)
          · exact h
        rcases hpair with h | h <;> rw [h] at hb
        · exact hb
        · rw [hM.bi_symm]; exact hb

/-- No unshielded collider of `M` is absent from `M0`. -/
def NoNewColliders (M M0 : ADMG n) : Prop :=
  ∀ a c b, a ≠ b → M.adj a b = false → M.adj a c = true → M.adj c b = true →
    M.markAt a c = some .arrow → M.markAt b c = some .arrow →
    M0.markAt a c = some .arrow ∧ M0.markAt b c = some .arrow

instance (M M0 : ADMG n) : Decidable (NoNewColliders M M0) := by
  unfold NoNewColliders; infer_instance

theorem MEC.noNewColliders {M0 M : ADMG n} (hM0 : M0.IsMAG) (hM : MEC M0 M) :
    NoNewColliders M M0 :=
  fun _ _ _ hab hn hac hcb h1 h2 => MEC.collider_of_collider hM0 hM hab hn hac hcb ⟨h1, h2⟩

/-- Every MAG of the class of `M0` is an orientation of the skeleton `E` of `M0` that is
well-formed, ancestral and creates no new unshielded collider. -/
theorem MEC.exists_orient {M0 M : ADMG n} (E : List (Fin n × Fin n))
    (hE : ∀ i j, M0.adj i j = true ↔ (i, j) ∈ E ∨ (j, i) ∈ E) (hM0 : M0.IsMAG)
    (hM : MEC M0 M) :
    ∃ L ∈ allOrient E, M = orientL L ∧ NoNewColliders (orientL L) M0 ∧ (orientL L).WF ∧
      (orientL L).Ancestral := by
  have hadj : ∀ i j, M.adj i j = true ↔ (i, j) ∈ E ∨ (j, i) ∈ E := by
    intro i j
    rw [MEC.adj_eq hM0 hM]
    exact hE i j
  have heq := eq_orientL E hM.1.wf hM.1.simple hadj
  refine ⟨E.map (fun e => (e, codeOf M e)), map_mem_allOrient _ E, heq, ?_, ?_, ?_⟩
  · rw [← heq]; exact MEC.noNewColliders hM0 hM
  · rw [← heq]; exact hM.1.wf
  · rw [← heq]; exact hM.1.ancestral

/-- A property of every MAG of the class of `M0`, checked on the orientations of its skeleton. -/
theorem MEC.forall_of_orient {M0 : ADMG n} (E : List (Fin n × Fin n))
    (hE : ∀ i j, M0.adj i j = true ↔ (i, j) ∈ E ∨ (j, i) ∈ E) (hM0 : M0.IsMAG)
    {Q : ADMG n → Prop}
    (h : ∀ L ∈ allOrient E, NoNewColliders (orientL L) M0 → (orientL L).WF →
      (orientL L).Ancestral → MEC M0 (orientL L) → Q (orientL L)) :
    ∀ M, MEC M0 M → Q M := by
  intro M hM
  obtain ⟨L, hL, rfl, hnc, hwf, hanc⟩ := MEC.exists_orient E hE hM0 hM
  exact h L hL hnc hwf hanc hM

end Mec
