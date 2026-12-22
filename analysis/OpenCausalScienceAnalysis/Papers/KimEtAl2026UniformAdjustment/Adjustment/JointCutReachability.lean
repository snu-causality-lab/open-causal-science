import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.MoralTerminalBridge
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.MaximalProjectionCompletion

namespace NPAdjustment.JointCutReachability

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion
open NPAdjustment.HiddenTerminalCuts

variable {V : Type} [Fintype V] [DecidableEq V]

/-- One simultaneous expansion of a materialized finite frontier. -/
def grow (e : Rel V) [DecidableRel e] (s : Finset V) : Finset V :=
  Finset.univ.filter (fun v => v ∈ s ∨ ∃ u ∈ s, e u v)

theorem mem_grow (e : Rel V) [DecidableRel e] (s : Finset V) (v : V) :
    v ∈ grow e s ↔ v ∈ s ∨ ∃ u ∈ s, e u v := by
  simp [grow]

def scan (e : Rel V) [DecidableRel e] (a : V) : ℕ → Finset V
  | 0 => {a}
  | k + 1 => grow e (scan e a k)

private theorem scan_stable {e : Rel V} [DecidableRel e] {a : V} {i : ℕ}
    (h : scan e a (i + 1) = scan e a i) (d : ℕ) : scan e a (i + d) = scan e a i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ]
    change grow e (scan e a (i + d)) = scan e a i
    rw [ih]
    exact h

private theorem scan_fixed (e : Rel V) [DecidableRel e] (a : V) :
    grow e (scan e a (Fintype.card V)) = scan e a (Fintype.card V) := by
  let m := Fintype.card V
  change scan e a (m + 1) = scan e a m
  by_contra notFixed
  have strict (i : ℕ) (hi : i ≤ m) : (scan e a i).card < (scan e a (i + 1)).card := by
    apply Finset.card_lt_card
    refine ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro v hv
      exact (mem_grow e _ v).mpr (.inl hv)
    · intro same
      have stable := scan_stable same.symm (m - i)
      rw [Nat.add_sub_of_le hi] at stable
      apply notFixed
      change grow e (scan e a m) = scan e a m
      rw [stable]
      exact same.symm
  have lower (i : ℕ) (hi : i ≤ m + 1) : i ≤ (scan e a i).card := by
    induction i with
    | zero => omega
    | succ i ih =>
      have step := strict i (by omega)
      have before := ih (by omega)
      omega
  have big := lower (m + 1) le_rfl
  have bounded := Finset.card_le_univ (scan e a (m + 1))
  change (scan e a (m + 1)).card ≤ m at bounded
  omega

/-- Reflexive directed reachability, with at most `card V` rounds. -/
def reached (e : Rel V) [DecidableRel e] (a : V) : Finset V :=
  scan e a (Fintype.card V)

theorem reached_iff (e : Rel V) [DecidableRel e] (a b : V) :
    b ∈ reached e a ↔ Ancestor e a b := by
  constructor
  · have sound (k : ℕ) (v : V) (hv : v ∈ scan e a k) : Ancestor e a v := by
      induction k generalizing v with
      | zero =>
        have eq : v = a := Finset.mem_singleton.mp hv
        subst v
        exact .refl _
      | succ k ih =>
        rcases (mem_grow e _ v).mp hv with h | ⟨u, inU, link⟩
        · exact ih v h
        · exact .tail (ih u inU) link
    exact sound (Fintype.card V) b
  · have self (k : ℕ) : a ∈ scan e a k := by
      induction k with
      | zero => simp [scan]
      | succ k ih => exact (mem_grow e _ a).mpr (.inl ih)
    intro h
    induction h with
    | refl => exact self _
    | tail _ link ih =>
      change _ ∈ scan e a (Fintype.card V)
      rw [← scan_fixed e a]
      exact (mem_grow e _ _).mpr (.inr ⟨_, ih, link⟩)

@[instance_reducible] def decidableAncestor (e : Rel V) [DecidableRel e] : DecidableRel (Ancestor e) :=
  fun a b => decidable_of_iff (b ∈ reached e a) (reached_iff e a b)

omit [Fintype V] [DecidableEq V] in
theorem reach_iff_symmetric_ancestor (e : Rel V) (a b : V) :
    Reach e a b ↔ Ancestor (fun u v => e u v ∨ e v u) a b := by
  constructor
  · intro path
    induction path with
    | refl => exact .refl _
    | step _ link ih => exact .tail ih link
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ link ih => exact .step ih link

@[instance_reducible] def decidableReach (e : Rel V) [DecidableRel e] : DecidableRel (Reach e) :=
  fun a b =>
    letI := decidableAncestor (fun u v => e u v ∨ e v u)
    decidable_of_iff _ (reach_iff_symmetric_ancestor e a b).symm

end NPAdjustment.JointCutReachability

#print axioms NPAdjustment.JointCutReachability.reached_iff
#print axioms NPAdjustment.JointCutReachability.reach_iff_symmetric_ancestor
