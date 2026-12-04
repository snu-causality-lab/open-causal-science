module
public import Std

/-! The decomposition of an order at its first forbidden prefix, used
in the permutation counts of Wienöbst, Bannach and Liśkiewicz (2023). -/

namespace OpenCausalScience.Papers.WienobstEtAl2023.ForbiddenPrefixes

@[expose] public section

variable {α : Type}

def PrefixSet (s order : List α) : Prop := (order.take s.length).Perm s

def FirstForbidden (sets : Nat → List α) (i : Nat) (order : List α) : Prop :=
  PrefixSet (sets i) order ∧ ∀ j < i, ¬ PrefixSet (sets j) order

private theorem prefixSet_append {s left right : List α} (h : s.length ≤ left.length) :
    PrefixSet s (left ++ right) ↔ PrefixSet s left := by
  unfold PrefixSet
  rw [List.take_append_of_le_length h]

theorem firstForbidden_append (sets : Nat → List α) (i : Nat) {left right : List α}
    (part : left.Perm (sets i)) (sizes : ∀ j < i, (sets j).length ≤ (sets i).length) :
    FirstForbidden sets i (left ++ right) ↔ ∀ j < i, ¬ PrefixSet (sets j) left := by
  have len := part.length_eq
  have within (j : Nat) (hj : j < i) : (sets j).length ≤ left.length := by
    simpa only [len] using sizes j hj
  constructor
  · intro h j hj hleft
    exact h.2 j hj ((prefixSet_append (right := right) (within j hj)).2 hleft)
  · intro h
    refine ⟨?_, fun j hj hp => h j hj ((prefixSet_append (right := right) (within j hj)).1 hp)⟩
    unfold PrefixSet
    rw [← len, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    exact part

theorem firstForbidden_iff_cut (sets : Nat → List α) (i : Nat) (order : List α)
    (sizes : ∀ j < i, (sets j).length ≤ (sets i).length) :
    FirstForbidden sets i order ↔ ∃ left right, order = left ++ right ∧
      left.Perm (sets i) ∧ (∀ j < i, ¬ PrefixSet (sets j) left) := by
  constructor
  · intro h
    have cut := (List.take_append_drop (sets i).length order).symm
    refine ⟨order.take (sets i).length, order.drop (sets i).length, cut, h.1, ?_⟩
    exact (firstForbidden_append sets i h.1 sizes).1 (cut ▸ h)
  · rintro ⟨left, right, rfl, part, earlier⟩
    exact (firstForbidden_append sets i part sizes).2 earlier

theorem firstForbidden_unique {sets : Nat → List α} {order : List α} {i j : Nat}
    (hi : FirstForbidden sets i order) (hj : FirstForbidden sets j order) : i = j := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun h => hi.2 j h hj.1)
  · exact Nat.le_of_not_gt (fun h => hj.2 i h hi.1)

theorem perm_cancel_prefix (front : List α) {l r : List α}
    (perm : (front ++ l).Perm (front ++ r)) : l.Perm r := by
  induction front with
  | nil => exact perm
  | cons _ _ ih => exact ih perm.cons_inv

abbrev Rejected (sets : Nat → List α) (i : Nat) (clique : List α) :=
  {order : List α // order.Perm clique ∧ FirstForbidden sets i order}

abbrev PrefixOrders (sets : Nat → List α) (i : Nat) :=
  {order : List α // order.Perm (sets i) ∧ ∀ j < i, ¬ PrefixSet (sets j) order}

abbrev ComplementOrders (complement : List α) :=
  {order : List α // order.Perm complement}

def glue (sets : Nat → List α) (i : Nat) (clique complement : List α)
    (partition : (sets i ++ complement).Perm clique)
    (sizes : ∀ j < i, (sets j).length ≤ (sets i).length)
    (pair : PrefixOrders sets i × ComplementOrders complement) : Rejected sets i clique :=
  ⟨pair.1.val ++ pair.2.val, (pair.1.property.1.append pair.2.property).trans partition,
    (firstForbidden_append sets i pair.1.property.1 sizes).mpr pair.1.property.2⟩

def cut (sets : Nat → List α) (i : Nat) (clique complement : List α)
    (partition : (sets i ++ complement).Perm clique)
    (sizes : ∀ j < i, (sets j).length ≤ (sets i).length)
    (rejected : Rejected sets i clique) : PrefixOrders sets i × ComplementOrders complement := by
  let front := rejected.val.take (sets i).length
  let suffix := rejected.val.drop (sets i).length
  have split : front ++ suffix = rejected.val := List.take_append_drop _ _
  have first : front.Perm (sets i) := rejected.property.2.1
  have earlier : ∀ j < i, ¬ PrefixSet (sets j) front :=
    (firstForbidden_append sets i (right := suffix) first sizes).mp (split.symm ▸ rejected.property.2)
  refine (⟨front, first, earlier⟩, ⟨suffix, ?_⟩)
  apply perm_cancel_prefix (sets i)
  exact ((first.symm.append (List.Perm.refl suffix)).trans
    ((List.Perm.of_eq split).trans rejected.property.1)).trans partition.symm

theorem glue_cut (sets : Nat → List α) (i : Nat) (clique complement : List α)
    (partition : (sets i ++ complement).Perm clique)
    (sizes : ∀ j < i, (sets j).length ≤ (sets i).length)
    (rejected : Rejected sets i clique) :
    glue sets i clique complement partition sizes (cut sets i clique complement partition sizes rejected) =
      rejected := by
  apply Subtype.ext
  exact List.take_append_drop _ _

/-- The first forbidden-prefix class is in bijection with the permitted
prefix orders paired with permutations of the clique complement. -/
theorem cut_glue (sets : Nat → List α) (i : Nat) (clique complement : List α)
    (partition : (sets i ++ complement).Perm clique)
    (sizes : ∀ j < i, (sets j).length ≤ (sets i).length)
    (pair : PrefixOrders sets i × ComplementOrders complement) :
    cut sets i clique complement partition sizes (glue sets i clique complement partition sizes pair) =
      pair := by
  have len := pair.1.property.1.length_eq
  apply Prod.ext <;> apply Subtype.ext
  · change (pair.1.val ++ pair.2.val).take (sets i).length = pair.1.val
    rw [← len, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  · change (pair.1.val ++ pair.2.val).drop (sets i).length = pair.2.val
    rw [← len, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length]
    rfl

end
end OpenCausalScience.Papers.WienobstEtAl2023.ForbiddenPrefixes
