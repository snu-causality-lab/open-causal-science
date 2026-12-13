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

def pairAnterior (G : MixedGraph n) (x y : Fin n) : Fin n → Bool :=
  G.queryAnterior (· == x) (· == y) (fun _ => false)

/-- An edge in the exact oracle skeleton. -/
def oracleAdjacent (G : MixedGraph n) (x y : Fin n) : Bool :=
  G.colliderAugmented (pairAnterior G x y) x y

/-- The neighbors of the first endpoint in the augmented endpoint
anterior graph, with the other endpoint excluded. -/
def anteriorNeighborSeparator (G : MixedGraph n) (x y : Fin n) (v : Fin n) : Bool :=
  G.colliderAugmented (pairAnterior G x y) x v && (v != y)

theorem collider_walk_in_full_graph {G : MixedGraph n} {A : Fin n → Bool}
    {u v : Arrival n} (walk : G.ColliderWalk A u v) : G.ColliderWalk (fun _ => true) u v := by
  induction walk with
  | single _ _ edge => exact .single rfl rfl edge
  | join _ _ left right => exact .join left right

theorem oracle_nonadjacent_of_separator (G : MixedGraph n) {x y : Fin n}
    (distinct : x ≠ y) {Z : Fin n → Bool} (outsideX : Z x = false)
    (outsideY : Z y = false) (separated : ¬ G.WalkConnected (· == x) (· == y) Z) :
    oracleAdjacent G x y = false := by
  apply Bool.eq_false_iff.mpr
  intro edge
  have originalSeparated := (G.no_walkConnected_iff_augmented_separated (· == x) (· == y) Z
    (fun _ hx => (of_decide_eq_true hx).symm ▸ outsideX)
    (fun _ hy => (of_decide_eq_true hy).symm ▸ outsideY)
    (fun v hv => by
      have h : v = x := by simpa using hv
      simp [h, distinct])).mp separated
  apply originalSeparated y (by simp)
  exact lift_clamped_reach (I := fun _ => false) (fun _ impossible => by simp at impossible)
    (.step (.seed (by simp)) (fun h => Bool.false_ne_true (outsideX.symm.trans h.1)) edge)

theorem neighbor_separator_outside (G : MixedGraph n) (x y : Fin n) :
    anteriorNeighborSeparator G x y x = false ∧ anteriorNeighborSeparator G x y y = false := by
  exact ⟨by simp [anteriorNeighborSeparator, colliderAugmented],
    by simp [anteriorNeighborSeparator]⟩

theorem neighbor_separator_in_blanket (G : MixedGraph n) (x y : Fin n) {v : Fin n}
    (member : anteriorNeighborSeparator G x y v = true) : colliderBlanket G x v = true := by
  obtain ⟨distinct, outgoing, incoming, route⟩ := (G.collider_augmented_iff _ x v).mp
    (Bool.and_eq_true_iff.mp member).1
  exact (G.collider_augmented_iff _ _ _).mpr
    ⟨distinct, outgoing, incoming, collider_walk_in_full_graph route⟩

theorem anterior_neighbor_separator_correct (G : MixedGraph n) {x y : Fin n}
    (distinct : x ≠ y) (nonadjacent : oracleAdjacent G x y = false) :
    ¬ G.WalkConnected (· == x) (· == y) (anteriorNeighborSeparator G x y) := by
  let S := anteriorNeighborSeparator G x y
  let A := pairAnterior G x y
  obtain ⟨sourceFree, targetFree⟩ := neighbor_separator_outside G x y
  have inside {v} (member : S v = true) : A v = true := by
    obtain ⟨_, _, _, route⟩ := (G.collider_augmented_iff A x v).mp
      (Bool.and_eq_true_iff.mp member).1
    exact route.target_relevant
  have querySame : A = G.queryAnterior (· == x) (· == y) S :=
    query_anterior_eq (I := fun _ => false) (fun _ impossible => by simp at impossible)
      (fun _ => inside)
  have atBoundary {v} (route : G.AugmentedReach A (· == x) S v) : v = x ∨ S v = true := by
    induction route with
    | seed hx => exact .inl (by simpa using hx)
    | step _ openVertex edge ih =>
      rcases ih with atSource | inS
      · subst atSource
        right
        exact Bool.and_eq_true_iff.mpr ⟨edge, by
          apply bne_iff_ne.mpr
          intro atTarget
          subst atTarget
          exact Bool.false_ne_true (nonadjacent.symm.trans edge)⟩
      · exact (openVertex inS).elim
  apply (G.no_walkConnected_iff_augmented_separated (· == x) (· == y) S
    (fun _ hx => (of_decide_eq_true hx).symm ▸ sourceFree)
    (fun _ hy => (of_decide_eq_true hy).symm ▸ targetFree)
    (fun v hv => by
      have h : v = x := by simpa using hv
      simp [h, distinct])).mpr
  rw [← querySame]
  intro v hy reachable
  have atTarget : v = y := by simpa using hy
  subst atTarget
  rcases atBoundary reachable with atSource | inS
  · exact distinct atSource.symm
  · exact Bool.false_ne_true (targetFree.symm.trans inS)

/-- For distinct vertices the executable oracle skeleton agrees with
failure of every legal separator search. -/
theorem oracle_adjacent_iff (G : MixedGraph n) {x y : Fin n} (different : x ≠ y) :
    oracleAdjacent G x y = true ↔
      ¬ ∃ Z : Fin n → Bool, Z x = false ∧ Z y = false ∧
        ¬ G.WalkConnected (· == x) (· == y) Z := by
  constructor
  · rintro adjacent ⟨Z, freeX, freeY, separating⟩
    exact Bool.false_ne_true ((oracle_nonadjacent_of_separator G different freeX freeY
      separating).symm.trans adjacent)
  · intro noSeparator
    cases adj : oracleAdjacent G x y
    · obtain ⟨freeX, freeY⟩ := neighbor_separator_outside G x y
      exact (noSeparator ⟨_, freeX, freeY, anterior_neighbor_separator_correct G different adj⟩).elim
    · rfl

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
    have nonadjacent := oracle_nonadjacent_of_separator G different outsideX outsideY separated
    obtain ⟨freeX, freeY⟩ := neighbor_separator_outside G x y
    exact ⟨_, freeX, freeY, fun _ => neighbor_separator_in_blanket G x y,
      anterior_neighbor_separator_correct G different nonadjacent⟩
  · rintro ⟨Z, outsideX, outsideY, _, separated⟩
    exact ⟨Z, outsideX, outsideY, separated⟩


/-- Algorithm 2, in a graph CI oracle. Conditioning on all other
vertices makes the query anterior set the whole graph. Any augmented
walk between the unconditioned endpoints then needs their direct
augmented adjacency. -/
theorem all_others_separation_iff_not_in_blanket (G : MixedGraph n) {x y : Fin n}
    (different : x ≠ y) :
    G.mSeparated (· == x) (· == y) (fun v => (v != x) && (v != y)) = true ↔
      colliderBlanket G x y = false := by
  let X : Fin n → Bool := (· == x)
  let Y : Fin n → Bool := (· == y)
  let S : Fin n → Bool := fun v => (v != x) && (v != y)
  have full : G.queryAnterior X Y S = fun _ => true := by
    funext v
    apply (G.anterior_iff _ v).mpr
    apply AnteriorOf.seed
    by_cases hx : v = x <;> by_cases hy : v = y <;> simp [X, Y, S, hx, hy]
  have freeX : S x = false := by simp [S]
  have freeY : S y = false := by simp [S]
  have atX {v : Fin n} (h : X v = true) : v = x := by simpa [X] using h
  have atY {v : Fin n} (h : Y v = true) : v = y := by simpa [Y] using h
  rw [G.m_separated_iff_no_walk, G.no_walkConnected_iff_augmented_separated X Y S
    (fun _ h => (atX h).symm ▸ freeX) (fun _ h => (atY h).symm ▸ freeY)
    (fun v h => by simp [Y, atX h, different]), full]
  constructor
  · intro separated
    apply Bool.eq_false_iff.mpr
    intro adjacent
    exact separated y (by simp [Y]) (.step (.seed (by simp [X]))
      (fun h => Bool.false_ne_true (freeX.symm.trans h)) adjacent)
  · intro nonadjacent v target reaches
    have boundary {u} (walk : G.AugmentedReach (fun _ => true) X S u) :
        u = x ∨ S u = true := by
      induction walk with
      | seed found => exact .inl (by simpa [X] using found)
      | @step before after _ openVertex edge ih =>
        rcases ih with same | blocked
        · subst before
          right
          have notX : after ≠ x := ((G.collider_augmented_iff _ _ _).mp edge).1.symm
          have notY : after ≠ y := by
            rintro rfl
            exact Bool.false_ne_true (nonadjacent.symm.trans edge)
          simp [S, notX, notY]
        · exact (openVertex blocked).elim
    have same : v = y := by simpa [Y] using target
    subst v
    exact (boundary reaches).elim (fun eq => different eq.symm)
      (fun h => Bool.false_ne_true (freeY.symm.trans h))

end

end OpenCausalScience.Papers.LiuEtAl2026MILCS.BlanketSeparator
