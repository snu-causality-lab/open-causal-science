import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutCompressed

/-!
# Recursion on the compressed sequence criterion

Fill the empty-parent entries first, one round per reverse bucket rank.
Test a prescribed incoming edge using the already computed later entries.
-/

namespace Mec.CtfMec.CutTables

open Mec.CtfMec.CutSuccess Mec.CtfMec.CutDetection Mec.CtfMec.CutSequence
open Mec.CtfMec.CutPaths Mec.CtfMec.CutCompressed

variable {n : ℕ} {I B D : Type} {X : Fin n → Type}

def rounds (q : Query I B X) (s : Plan q) (H : D → Parents n)
    (E : B → Fin n → Fin n → Prop) (L : Labels I n) : ℕ → I → Prop
  | 0 => fun _ => False
  | k + 1 => fun i => Test q s H (E (block q i)) (rounds q s H E L k) L i ∅

def entry (q : Query I B X) (s : Plan q) (H : D → Parents n)
    (E : B → Fin n → Fin n → Prop) (L : Labels I n) (rank : B → ℕ)
    (i : I) (P : Finset (Fin n)) : Prop :=
  Test q s H (E (block q i)) (rounds q s H E L (rank (block q i))) L i P

structure Input (q : Query I B X) (s : Plan q) (H : D → Parents n)
    (E : B → Fin n → Fin n → Prop) (L : Labels I n) (rank : B → ℕ) : Prop where
  layout : Layout q H rank
  graph : ∀ b, Graph q H b (E b)
  norm : ∀ b, Normal q s (E b) L
  possible : ∀ i p, E (block q i) p (q.owner i) → ∃ d, p ∈ H d (q.owner i)

variable {q : Query I B X} {s : Plan q} {H : D → Parents n}
  {E : B → Fin n → Fin n → Prop} {L : Labels I n} {rank : B → ℕ} {vis : Visible n}

theorem Input.rounds_iff (ok : Input q s H E L rank) (k : ℕ) :
    ∀ i, rank (block q i) < k → (rounds q s H E L k i ↔ marked q s H i) := by
  induction k with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ k ih =>
    intro i hi
    have graph := ok.graph (block q i)
    obtain ⟨r, ord⟩ := graph.seed
    obtain ⟨d, _⟩ := graph.extend r ord
    have allowed : ∃ d, (∅ : Finset (Fin n)) ⊆ H d (q.owner i) :=
      ⟨d, Finset.empty_subset _⟩
    change Test q s H (E (block q i)) (rounds q s H E L k) L i ∅ ↔ marked q s H i
    rw [(ok.norm _).test_iff graph allowed (by simp)]
    exact ok.layout.marked_iff (fun j hj => ih j (lt_of_lt_of_le hj (Nat.le_of_lt_succ hi)))

theorem Input.marked_iff (ok : Input q s H E L rank) (i : I) :
    entry q s H E L rank i ∅ ↔ marked q s H i :=
  ok.rounds_iff (rank (block q i) + 1) i (Nat.lt_succ_self _)

theorem Input.edge_iff (ok : Input q s H E L rank) (i : I) (p : Fin n)
    (edge : E (block q i) p (q.owner i)) :
    entry q s H E L rank i {p} ↔ oriented q s H i p := by
  obtain ⟨d, hp⟩ := ok.possible i p edge
  have allowed : ∃ d, ({p} : Finset (Fin n)) ⊆ H d (q.owner i) :=
    ⟨d, Finset.singleton_subset_iff.mpr hp⟩
  have near : ∀ v ∈ ({p} : Finset (Fin n)), E (block q i) v (q.owner i) := by
    simpa using edge
  rw [entry, (ok.norm _).test_iff (ok.graph _) allowed near]
  exact ok.layout.oriented_iff (fun j hj => ok.rounds_iff _ j hj) p

def Reject (q : Query I B X) (s : Plan q) (H : D → Parents n)
    (E : B → Fin n → Fin n → Prop) (L : Labels I n) (rank : B → ℕ) (vis : Visible n) : Prop :=
  (∃ i p, E (block q i) p (q.owner i) ∧ entry q s H E L rank i {p} ∧
    ∃ a, s i p = .inl a) ∨
  (∃ i p, entry q s H E L rank i ∅ ∧ External q H (q.owner i) p ∧
    ¬ vis p (q.owner i) ∧ ∃ a, s i p = .inl a) ∨
  (∃ i j p, entry q s H E L rank i ∅ ∧ q.pick (q.bucket (q.owner i)) = some j ∧
    External q H (q.owner i) p ∧ kind (s i p) ≠ kind (s j p))

theorem Input.reject_iff (ok : Input q s H E L rank) (vis : Visible n) :
    Reject q s H E L rank vis ↔ Failed q s H vis := by
  unfold Reject Failed Line8 Line11 Line12
  simp only [ok.marked_iff]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨i, p, edge, tested, lit⟩
    exact ⟨i, p, (ok.edge_iff _ _ edge).mp tested,
      ((ok.graph _).internal _ _ edge).1, lit⟩
  · rintro ⟨i, p, hp, same, lit⟩
    have edge : E (block q i) p (q.owner i) := by
      obtain ⟨d, _, incoming⟩ := hp
      obtain ⟨_, _, rep⟩ := (ok.graph (block q i)).project d
      exact ((rep _ _ same rfl).mp incoming).1
    exact ⟨i, p, edge, (ok.edge_iff _ _ edge).mpr hp, lit⟩

theorem Input.reject_witness (ok : Input q s H E L rank) (cfg : Setup q s H vis) :
    Reject q s H E L rank vis ↔ First q s H vis ∨ Second q s H :=
  (ok.reject_iff vis).trans cfg.failed_iff

theorem Input.success (ok : Input q s H E L rank) (cfg : Setup q s H vis)
    (pass : ¬ Reject q s H E L rank vis) (d : D) : Success q s (H d) :=
  cfg.success (fun h => pass ((ok.reject_iff vis).mpr h)) d

end Mec.CtfMec.CutTables
#print axioms Mec.CtfMec.CutTables.Input.rounds_iff
#print axioms Mec.CtfMec.CutTables.Input.marked_iff
#print axioms Mec.CtfMec.CutTables.Input.edge_iff
#print axioms Mec.CtfMec.CutTables.Input.reject_iff
#print axioms Mec.CtfMec.CutTables.Input.reject_witness
#print axioms Mec.CtfMec.CutTables.Input.success
