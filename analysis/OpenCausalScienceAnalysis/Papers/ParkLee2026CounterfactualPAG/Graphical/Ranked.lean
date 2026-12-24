prelude
import Init.Core
import Init.NotationExtra
import Init.TacticsExtra
import Init.Data.Nat.Basic

/-!
# Strictly ranked coordinate updates

The output type may depend on the coordinate. Iterating F for rank i + 1
steps suffices at i, even when the ranks have no common finite bound.
-/

namespace Mec.CtfMec.Ranked

variable {I : Type} {A : I → Type}

def Earlier (rank : I → Nat) (F : (∀ i, A i) → ∀ i, A i) : Prop :=
  ∀ i (a b : ∀ i, A i), (∀ j, rank j < rank i → a j = b j) → F a i = F b i

def iterate (d : ∀ i, A i) (F : (∀ i, A i) → ∀ i, A i) : Nat → ∀ i, A i
  | 0 => d
  | n + 1 => F (iterate d F n)

/-- Above the rank, a coordinate is independent of both the initial
assignment and the number of updates. -/
theorem stable (d e : ∀ i, A i) (rank : I → Nat) (F : (∀ i, A i) → ∀ i, A i)
    (h : Earlier rank F) (m n : Nat) (i : I) (hm : rank i < m) (hn : rank i < n) :
    iterate d F m i = iterate e F n i := by
  induction m generalizing n i with
  | zero => exact False.elim (Nat.not_lt_zero _ hm)
  | succ m ih =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ hn)
    | succ n =>
      rw [iterate, iterate]
      apply h i
      intro j hj
      exact ih n j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hm))
        (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hn))

def solution (d : ∀ i, A i) (rank : I → Nat) (F : (∀ i, A i) → ∀ i, A i) : ∀ i, A i :=
  fun i => iterate d F (rank i + 1) i

theorem solution_solves (d : ∀ i, A i) (rank : I → Nat) (F : (∀ i, A i) → ∀ i, A i)
    (h : Earlier rank F) (i : I) :
    F (solution d rank F) i = solution d rank F i := by
  change F (solution d rank F) i = F (iterate d F (rank i)) i
  apply h i
  intro j hj
  exact stable d d rank F h _ _ j (Nat.lt_succ_self _) hj

theorem fixed_iterate (b : ∀ i, A i) (F : (∀ i, A i) → ∀ i, A i)
    (hb : ∀ i, F b i = b i) (n : Nat) : iterate b F n = b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate, ih]
    exact funext hb

theorem unique_solution (d : ∀ i, A i) (rank : I → Nat)
    (F : (∀ i, A i) → ∀ i, A i) (h : Earlier rank F) :
    ∃ a, (∀ i, F a i = a i) ∧ ∀ b, (∀ i, F b i = b i) → b = a := by
  refine ⟨solution d rank F, solution_solves d rank F h, ?_⟩
  intro b hb
  apply funext
  intro i
  have eq := stable b d rank F h (rank i + 1) (rank i + 1) i
    (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  rw [fixed_iterate b F hb] at eq
  exact eq

end Mec.CtfMec.Ranked
