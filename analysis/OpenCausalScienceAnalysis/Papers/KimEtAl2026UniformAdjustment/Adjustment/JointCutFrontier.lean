import Mathlib.Data.Finset.Prod
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointCutReachability

/-! Materialized finite multi-source reachability, counting one probe per
tested adjacency-table entry. -/

namespace NPAdjustment.JointCutFrontier

open CtfLean.BowDownward

variable {V : Type} [Fintype V] [DecidableEq V]

def frontierPairs (s : Finset V) : Finset (V × V) :=
  s ×ˢ Finset.univ

def step (e : Rel V) [DecidableRel e] (s : Finset V) : Finset V :=
  s ∪ ((frontierPairs s).filter (fun pair => e pair.1 pair.2)).image Prod.snd

theorem mem_step (e : Rel V) [DecidableRel e] (s : Finset V) (v : V) :
    v ∈ step e s ↔ v ∈ s ∨ ∃ u ∈ s, e u v := by
  simp only [step, Finset.mem_union, Finset.mem_image, Finset.mem_filter, frontierPairs,
    Finset.mem_product, Finset.mem_univ, and_true]
  constructor
  · rintro (there | ⟨⟨u, w⟩, ⟨seed, adj⟩, rfl⟩)
    · exact .inl there
    · exact .inr ⟨u, seed, adj⟩
  · rintro (there | ⟨u, seed, adj⟩)
    · exact .inl there
    · exact .inr ⟨(u, v), ⟨seed, adj⟩, rfl⟩

/-- Each round records the size of the pair table filtered in that round. -/
def scan (e : Rel V) [DecidableRel e] (seeds : Finset V) : ℕ → Finset V × ℕ
  | 0 => (seeds, 0)
  | n + 1 =>
    let prev := scan e seeds n
    (step e prev.1, prev.2 + (frontierPairs prev.1).card)

private theorem stable {e : Rel V} [DecidableRel e] {seeds : Finset V} {i : ℕ}
    (h : (scan e seeds (i + 1)).1 = (scan e seeds i).1) (d : ℕ) :
    (scan e seeds (i + d)).1 = (scan e seeds i).1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ]
    change step e (scan e seeds (i + d)).1 = (scan e seeds i).1
    rw [ih]
    exact h

private theorem fixed (e : Rel V) [DecidableRel e] (seeds : Finset V) :
    step e (scan e seeds (Fintype.card V)).1 = (scan e seeds (Fintype.card V)).1 := by
  let m := Fintype.card V
  change (scan e seeds (m + 1)).1 = (scan e seeds m).1
  by_contra notFixed
  have strict (i : ℕ) (hi : i ≤ m) : (scan e seeds i).1.card < (scan e seeds (i + 1)).1.card := by
    apply Finset.card_lt_card
    refine ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro v hv
      exact (mem_step e _ v).mpr (.inl hv)
    · intro same
      have later := stable same.symm (m - i)
      rw [Nat.add_sub_of_le hi] at later
      apply notFixed
      change step e (scan e seeds m).1 = (scan e seeds m).1
      rw [later]
      exact same.symm
  have lower (i : ℕ) (hi : i ≤ m + 1) : i ≤ (scan e seeds i).1.card := by
    induction i with
    | zero => omega
    | succ i ih =>
      have grows := strict i (by omega)
      have before := ih (by omega)
      omega
  have big := lower (m + 1) le_rfl
  have bounded := Finset.card_le_univ (scan e seeds (m + 1)).1
  change (scan e seeds (m + 1)).1.card ≤ m at bounded
  omega

theorem scan_iff (e : Rel V) [DecidableRel e] (seeds : Finset V) (b : V) :
    b ∈ (scan e seeds (Fintype.card V)).1 ↔ ∃ a ∈ seeds, Ancestor e a b := by
  constructor
  · have sound (k : ℕ) (v : V) (hv : v ∈ (scan e seeds k).1) : ∃ a ∈ seeds, Ancestor e a v := by
      induction k generalizing v with
      | zero => exact ⟨v, hv, .refl _⟩
      | succ k ih =>
        rcases (mem_step e _ v).mp hv with h | ⟨u, inU, link⟩
        · exact ih v h
        · obtain ⟨a, ha, path⟩ := ih u inU
          exact ⟨a, ha, .tail path link⟩
    exact sound (Fintype.card V) b
  · rintro ⟨a, ha, path⟩
    have self (k : ℕ) : a ∈ (scan e seeds k).1 := by
      induction k with
      | zero => exact ha
      | succ k ih => exact (mem_step e _ a).mpr (.inl ih)
    induction path with
    | refl => exact self _
    | tail _ link ih =>
      rw [← fixed e seeds]
      exact (mem_step e _ _).mpr (.inr ⟨_, ih, link⟩)

theorem scan_probes_le (e : Rel V) [DecidableRel e] (seeds : Finset V) (rounds : ℕ) :
    (scan e seeds rounds).2 ≤ rounds * (Fintype.card V * Fintype.card V) := by
  induction rounds with
  | zero => simp [scan]
  | succ rounds ih =>
    change (scan e seeds rounds).2 + (frontierPairs (scan e seeds rounds).1).card ≤ _
    rw [Nat.succ_mul, frontierPairs, Finset.card_product, Finset.card_univ]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ (Finset.card_le_univ _))

end NPAdjustment.JointCutFrontier

#print axioms NPAdjustment.JointCutFrontier.scan_iff
#print axioms NPAdjustment.JointCutFrontier.scan_probes_le
