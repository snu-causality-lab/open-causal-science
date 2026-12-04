module
public import Std

/-! Finite ranks for the sum and product branches of clique picking.
A uniform rank gives each represented choice one preimage. -/

namespace OpenCausalScience.Papers.WienobstEtAl2023.RankSampling

@[expose] public section

def joinSum (m n : Nat) : Sum (Fin m) (Fin n) → Fin (m + n)
  | .inl a => ⟨a.val, by have h := a.isLt; omega⟩
  | .inr b => ⟨m + b.val, by have h := b.isLt; omega⟩

def splitSum (m n : Nat) (i : Fin (m + n)) : Sum (Fin m) (Fin n) :=
  if h : i.val < m then .inl ⟨i.val, h⟩
  else .inr ⟨i.val - m, by have hi := i.isLt; omega⟩

private theorem split_joinSum (m n : Nat) (c : Sum (Fin m) (Fin n)) :
    splitSum m n (joinSum m n c) = c := by
  cases c with
  | inl a => simp [splitSum, joinSum, a.isLt]
  | inr b =>
    have h : ¬ m + b.val < m := by omega
    simp [splitSum, joinSum, h]

private theorem join_splitSum (m n : Nat) (i : Fin (m + n)) :
    joinSum m n (splitSum m n i) = i := by
  unfold splitSum
  split
  · apply Fin.ext
    rfl
  · apply Fin.ext
    simp only [joinSum]
    omega

def joinProd (m n : Nat) (c : Fin m × Fin n) : Fin (m * n) :=
  ⟨c.1.val * n + c.2.val, by
    have right := c.2.isLt
    have left := Nat.mul_le_mul_right n (Nat.succ_le_of_lt c.1.isLt)
    rw [Nat.succ_mul] at left
    omega⟩

def splitProd (m n : Nat) (i : Fin (m * n)) : Fin m × Fin n :=
  have pos : 0 < n := by
    have hi := i.isLt
    cases n <;> simp_all
  (⟨i.val / n, (Nat.div_lt_iff_lt_mul pos).2 i.isLt⟩,
    ⟨i.val % n, Nat.mod_lt _ pos⟩)

private theorem join_splitProd (m n : Nat) (i : Fin (m * n)) :
    joinProd m n (splitProd m n i) = i := by
  apply Fin.ext
  change i.val / n * n + i.val % n = i.val
  rw [Nat.mul_comm (i.val / n) n]
  exact Nat.div_add_mod i.val n

private theorem split_joinProd (m n : Nat) (c : Fin m × Fin n) :
    splitProd m n (joinProd m n c) = c := by
  obtain ⟨a, b⟩ := c
  have hb := b.isLt
  have pos : 0 < n := by omega
  have upper : (a.val * n + b.val) / n < a.val + 1 := by
    apply (Nat.div_lt_iff_lt_mul pos).2
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have lower : ¬ (a.val * n + b.val) / n < a.val := by
    intro h
    have bad := (Nat.div_lt_iff_lt_mul pos).1 h
    omega
  have quotient : (a.val * n + b.val) / n = a.val := by omega
  apply Prod.ext <;> apply Fin.ext
  · exact quotient
  · change (a.val * n + b.val) % n = b.val
    have h := Nat.div_add_mod (a.val * n + b.val) n
    rw [quotient, Nat.mul_comm n a.val] at h
    omega

/-- Alternatives contribute disjoint blocks of ranks. Independent components
consume mixed-radix digits. Each leaf represents zero or one completion. -/
inductive RankPlan
  | empty
  | one
  | alternative (left right : RankPlan)
  | independent (left right : RankPlan)

namespace RankPlan

def count : RankPlan → Nat
  | .empty => 0
  | .one => 1
  | .alternative l r => l.count + r.count
  | .independent l r => l.count * r.count

def Choice : RankPlan → Type
  | .empty => Empty
  | .one => Unit
  | .alternative l r => Sum l.Choice r.Choice
  | .independent l r => l.Choice × r.Choice

def encode : (p : RankPlan) → p.Choice → Fin p.count
  | .empty, c => nomatch c
  | .one, _ => ⟨0, by decide⟩
  | .alternative l r, .inl c => joinSum l.count r.count (.inl (encode l c))
  | .alternative l r, .inr c => joinSum l.count r.count (.inr (encode r c))
  | .independent l r, (a, b) => joinProd l.count r.count (encode l a, encode r b)

def decode : (p : RankPlan) → Fin p.count → p.Choice
  | .empty, i => False.elim (by exact Nat.not_lt_zero _ i.isLt)
  | .one, _ => ()
  | .alternative l r, i =>
    match splitSum l.count r.count i with
    | .inl a => .inl (decode l a)
    | .inr b => .inr (decode r b)
  | .independent l r, i =>
    let pair := splitProd l.count r.count i
    (decode l pair.1, decode r pair.2)

theorem decode_encode : (p : RankPlan) → (c : p.Choice) → decode p (encode p c) = c
  | .empty, c => nomatch c
  | .one, () => rfl
  | .alternative l _, .inl c => by
    simp only [decode, encode, split_joinSum, decode_encode l c]
    rfl
  | .alternative _ r, .inr c => by
    simp only [decode, encode, split_joinSum, decode_encode r c]
    rfl
  | .independent l r, (a, b) => by
    simp only [decode, encode, split_joinProd, decode_encode l a, decode_encode r b]
    rfl

theorem encode_decode : (p : RankPlan) → (i : Fin p.count) → encode p (decode p i) = i
  | .empty, i => False.elim (by exact Nat.not_lt_zero _ i.isLt)
  | .one, i => by
    apply Fin.ext
    have hi : i.val < 1 := i.isLt
    change 0 = i.val
    omega
  | .alternative l r, i => by
    rw [decode]
    cases h : splitSum l.count r.count i with
    | inl a =>
      rw [encode, encode_decode l a, ← h]
      exact join_splitSum l.count r.count i
    | inr b =>
      rw [encode, encode_decode r b, ← h]
      exact join_splitSum l.count r.count i
  | .independent l r, i => by
    simp only [decode, encode, encode_decode l _, encode_decode r _]
    exact join_splitProd l.count r.count i

theorem decode_eq_iff (p : RankPlan) (i : Fin p.count) (c : p.Choice) :
    decode p i = c ↔ i = encode p c := by
  constructor
  · intro h
    rw [← h, encode_decode]
  · rintro rfl
    exact decode_encode p c

end RankPlan
end
end OpenCausalScience.Papers.WienobstEtAl2023.RankSampling
