module
public import OpenCausalScience.Graph.MixedSeparators

/-! # Searching for a separator inside the target blanket

Liu et al., arXiv:2612.10686v1, Theorem 2 and Appendix E.2.
The graph version takes the blanket to be the set of collider-connected
vertices other than the target. If a separator exists, the neighbors of
the target in the collider augmentation on the endpoint anterior set
form a separator contained in that blanket. The source's identification
of this graphical set with a population blanket under faithfulness
is a premise of its application to the CI oracle.
https://arxiv.org/pdf/2612.10686v1#page=7
-/

namespace OpenCausalScience.Papers.LiuEtAl2026MILCS.BlanketSeparator

open MixedGraph

@[expose] public section

variable {n : Nat}

/-- The other endpoints of collider paths from the target. -/
def colliderBlanket (G : MixedGraph n) (x : Fin n) : Fin n → Bool :=
  G.colliderAugmented (fun _ => true) x

private theorem collider_walk_in_full_graph {G : MixedGraph n} {A : Fin n → Bool}
    {u v : Arrival n} (walk : G.ColliderWalk A u v) : G.ColliderWalk (fun _ => true) u v := by
  induction walk with
  | single _ _ edge => exact .single rfl rfl edge
  | join _ _ left right => exact .join left right

/-- If any legal conditioning set m-separates two distinct vertices, one
can choose such a set entirely in the first vertex's collider blanket. -/
theorem exists_blanket_separator_iff (G : MixedGraph n) {x y : Fin n} (different : x ≠ y) :
    (∃ Z : Fin n → Bool, Z x = false ∧ Z y = false ∧
      ¬ G.WalkConnected (· == x) (· == y) Z) ↔
    (∃ Z : Fin n → Bool, Z x = false ∧ Z y = false ∧
      (∀ v, Z v = true → colliderBlanket G x v = true) ∧
      ¬ G.WalkConnected (· == x) (· == y) Z) := by
  constructor
  · rintro ⟨Z, outsideX, outsideY, separated⟩
    let X : Fin n → Bool := (· == x)
    let Y : Fin n → Bool := (· == y)
    let empty : Fin n → Bool := fun _ => false
    let A := G.queryAnterior X Y empty
    let S : Fin n → Bool := fun v => G.colliderAugmented A x v && (v != y)
    have atX {v} (member : X v = true) : v = x := by simpa [X] using member
    have atY {v} (member : Y v = true) : v = y := by simpa [Y] using member
    have disjoint (v) (member : X v = true) : Y v = false := by
      rw [atX member]
      simp [Y, different]
    have originalSeparated := (G.no_walkConnected_iff_augmented_separated X Y Z
      (fun _ hx => (atX hx).symm ▸ outsideX) (fun _ hy => (atY hy).symm ▸ outsideY)
      disjoint).mp separated
    have noDirect : G.colliderAugmented A x y ≠ true := by
      intro edge
      apply originalSeparated y (by simp [Y])
      exact lift_clamped_reach (I := empty) (fun _ impossible => by simp [empty] at impossible)
        (.step (.seed (by simp [X])) (fun h => Bool.false_ne_true (outsideX.symm.trans h.1)) edge)
    have sourceFree : S x = false := by simp [S, colliderAugmented]
    have targetFree : S y = false := by simp [S]
    have inside {v} (member : S v = true) : A v = true := by
      obtain ⟨_, _, _, route⟩ := (G.collider_augmented_iff A x v).mp
        (Bool.and_eq_true_iff.mp member).1
      exact route.target_relevant
    have within {v} (member : S v = true) : colliderBlanket G x v = true := by
      obtain ⟨distinct, outgoing, incoming, route⟩ := (G.collider_augmented_iff A x v).mp
        (Bool.and_eq_true_iff.mp member).1
      exact (G.collider_augmented_iff _ _ _).mpr
        ⟨distinct, outgoing, incoming, collider_walk_in_full_graph route⟩
    have querySame : A = G.queryAnterior X Y S :=
      query_anterior_eq (I := empty) (fun _ impossible => by simp [empty] at impossible)
        (fun _ => inside)
    have atBoundary {v} (route : G.AugmentedReach A X S v) : v = x ∨ S v = true := by
      induction route with
      | seed hx => exact .inl (atX hx)
      | step _ openVertex edge ih =>
        rcases ih with atSource | inS
        · subst atSource
          right
          exact Bool.and_eq_true_iff.mpr ⟨edge, by
            apply bne_iff_ne.mpr
            intro atTarget
            subst atTarget
            exact noDirect edge⟩
        · exact (openVertex inS).elim
    refine ⟨S, sourceFree, targetFree, fun _ => within, ?_⟩
    apply (G.no_walkConnected_iff_augmented_separated X Y S
      (fun _ hx => (atX hx).symm ▸ sourceFree) (fun _ hy => (atY hy).symm ▸ targetFree)
      disjoint).mpr
    rw [← querySame]
    intro v hy reachable
    rw [atY hy] at reachable
    rcases atBoundary reachable with atSource | inS
    · exact different atSource.symm
    · exact Bool.false_ne_true (targetFree.symm.trans inS)
  · rintro ⟨Z, outsideX, outsideY, _, separated⟩
    exact ⟨Z, outsideX, outsideY, separated⟩

end

end OpenCausalScience.Papers.LiuEtAl2026MILCS.BlanketSeparator
