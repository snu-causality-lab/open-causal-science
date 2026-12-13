module
public import OpenCausalScience.Papers.LiuEtAl2026MILCS.BlanketSeparator
public import OpenCausalScience.Papers.LiuEtAl2026MILCS.InducingWitnesses

/-! The oracle skeleton and R0 decisions in Liu et al., arXiv:2612.10686v1,
Theorem 3. The off-center case uses ancestry preservation under marginalization:
a local arrowhead on X–Y implies that X is not a full-graph ancestor of Y.
The rule is stated on a ranked, no-selection MAG and a complete local
separator search. https://arxiv.org/pdf/2612.10686v1#page=7 -/

namespace OpenCausalScience.Papers.LiuEtAl2026MILCS.LocalColliders

open MixedGraph BlanketSeparator InducingWitnesses

@[expose] public section

variable {n : Nat}

def blanketRegion (G : MixedGraph n) (target : Fin n) (v : Fin n) : Bool :=
  (v == target) || colliderBlanket G target v

/-- A pair for which the local oracle finds no legal separator. -/
def LocallyAdjacent (G : MixedGraph n) (target x y : Fin n) : Prop :=
  ¬ ∃ Z : Fin n → Bool, Z x = false ∧ Z y = false ∧
    (∀ v, Z v = true → blanketRegion G target v = true) ∧
    ¬ G.WalkConnected (· == x) (· == y) Z

theorem target_local_adjacency_iff (G : MixedGraph n) {target v : Fin n}
    (distinct : target ≠ v) :
    LocallyAdjacent G target target v ↔ oracleAdjacent G target v = true := by
  rw [oracle_adjacent_iff G distinct]
  constructor
  · intro locallyAdjacent global
    obtain ⟨Z, freeT, freeV, inBlanket, separates⟩ :=
      (exists_blanket_separator_iff G distinct).mp global
    exact locallyAdjacent ⟨Z, freeT, freeV, fun u h => by
      simp [blanketRegion, inBlanket u h], separates⟩
  · rintro globallyAdjacent ⟨Z, freeT, freeV, _, separates⟩
    exact globallyAdjacent ⟨Z, freeT, freeV, separates⟩

theorem pair_anterior_ancestors {G : MixedGraph n} {x y v : Fin n}
    (included : pairAnterior G x y v = true) (head : ∃ w mark, G.edge v true w mark = true) :
    IsAncestor G v x ∨ IsAncestor G v y := by
  have anterior : G.AnteriorOf (fun u => (u == x) || (u == y)) v := by
    simpa [pairAnterior, queryAnterior] using (G.anterior_iff _ v).mp included
  exact (anterior.to_ancestor head).union

/-- The separator used in the off-center part of Theorem 3 lies in the
target blanket. A tail leaving X would force X to be an ancestor of Y. -/
theorem off_center_separator_in_region {G : MixedGraph n} {rank : Fin n → Nat}
    (strict : RankStrict G rank) (noLines : ∀ u v, G.edge u false v false = false)
    {t x y v : Fin n} {mark : Bool} (incoming : G.edge t mark x true = true)
    (nonancestor : ¬ IsAncestor G x y)
    (member : anteriorNeighborSeparator G x y v = true) : blanketRegion G t v = true := by
  by_cases same : v = t
  · simp [blanketRegion, same]
  obtain ⟨_, outgoing, arrival, path⟩ := (G.collider_augmented_iff _ x v).mp
      (Bool.and_eq_true_iff.mp member).1
  have startsWithHead : outgoing = true := by
    cases outgoing with
    | true => rfl
    | false =>
      obtain ⟨first, relevant, edge, _⟩ := path.first_edge
      obtain ⟨u, nextMark⟩ := first
      cases nextMark with
      | false => exact (Bool.false_ne_true ((noLines x u).symm.trans edge)).elim
      | true =>
          have head : ∃ w mark, G.edge u true w mark = true :=
            ⟨x, false, (G.symmetric _ _ _ _).symm.trans edge⟩
          exact (nonancestor
            (ancestor_of_tail_into_collider strict edge (pair_anterior_ancestors relevant head))).elim
  subst outgoing
  have whole : G.ColliderWalk (fun _ => true) (t, mark) (v, arrival) :=
    .join (.single rfl rfl incoming) (collider_walk_in_full_graph path)
  have blanket : colliderBlanket G t v = true :=
    (G.collider_augmented_iff _ _ _).mpr ⟨Ne.symm same, mark, arrival, whole⟩
  simp [blanketRegion, blanket]

theorem off_center_adjacency {G : MixedGraph n} {rank : Fin n → Nat}
    (strict : RankStrict G rank) (noLines : ∀ u v, G.edge u false v false = false)
    {t x y : Fin n} {mark : Bool} (incoming : G.edge t mark x true = true)
    (different : x ≠ y) (nonancestor : ¬ IsAncestor G x y)
    (locallyAdjacent : LocallyAdjacent G t x y) : oracleAdjacent G x y = true := by
  cases result : oracleAdjacent G x y
  · obtain ⟨freeX, freeY⟩ := neighbor_separator_outside G x y
    exact (locallyAdjacent ⟨_, freeX, freeY,
      fun _ => off_center_separator_in_region strict noLines incoming nonancestor,
      anterior_neighbor_separator_correct G different result⟩).elim
  · rfl

/-- The length-two path makes a noncollider incompatible with a
separating set that omits the middle. This is the R0 step in V1 and V2. -/
theorem collider_of_separator_omitting_middle {G : MixedGraph n}
    {x v y : Fin n} {p a b q : Bool} {S : Fin n → Bool}
    (left : G.edge x p v a = true) (right : G.edge v b y q = true)
    (omits : S v = false) (separates : ¬ G.WalkConnected (· == x) (· == y) S) :
    a = true ∧ b = true := by
  have openIfNoncollider (noncollider : (a && b) = false) : False := by
    apply separates
    exact ⟨(v, a), (y, q), ⟨x, p, by simp, left⟩, .extend (.refl _)
      ⟨b, right, by simpa [openTurn, noncollider] using omits⟩, by simp⟩
  cases a <;> cases b <;> simp [openIfNoncollider]

/-- Every separator on the outside pair of a collider omits the middle,
including separators found inside a blanket. -/
theorem separator_omits_collider {G : MixedGraph n}
    {x v y : Fin n} {p q : Bool} {S : Fin n → Bool}
    (left : G.edge x p v true = true) (right : G.edge v true y q = true)
    (separates : ¬ G.WalkConnected (· == x) (· == y) S) : S v = false := by
  cases h : S v
  · rfl
  · apply False.elim
    apply separates
    exact ⟨(v, true), (y, q), ⟨x, p, by simp, left⟩, .extend (.refl _)
      ⟨true, right, .conditioned h⟩, by simp⟩

/-- The reverse off-center direction. Theorem 2 puts a separator for
T,Y in the blanket, and every such separator omits the collider X. -/
theorem off_center_collider_has_local_separator {G : MixedGraph n}
    {t x y : Fin n} {atT atY : Bool} (distinct : t ≠ y)
    (left : G.edge t atT x true = true) (right : G.edge x true y atY = true)
    (unshielded : oracleAdjacent G t y = false) :
    ∃ S : Fin n → Bool, S t = false ∧ S y = false ∧ S x = false ∧
      (∀ v, S v = true → blanketRegion G t v = true) ∧
      ¬ G.WalkConnected (· == t) (· == y) S := by
  obtain ⟨freeT, freeY⟩ := neighbor_separator_outside G t y
  have separated := anterior_neighbor_separator_correct G distinct unshielded
  refine ⟨_, freeT, freeY, separator_omits_collider left right separated, ?_, separated⟩
  intro v member
  simp [blanketRegion, neighbor_separator_in_blanket G t y member]


private theorem locally_adjacent_of_edge {G : MixedGraph n} {t x y : Fin n} {a b : Bool}
    (edge : G.edge x a y b = true) : LocallyAdjacent G t x y := by
  rintro ⟨S, _, _, _, separated⟩
  exact separated ⟨(y, b), (y, b), ⟨x, a, by simp, edge⟩, .refl _, by simp⟩

/-- Full-graph unshielded collider, expressed using marks in the MAG
and the full oracle skeleton. -/
def UnshieldedCollider (G : MixedGraph n) (x v y : Fin n) : Prop :=
  oracleAdjacent G x y = false ∧
    ∃ a b, G.edge x a v true = true ∧ G.edge v true y b = true

/-- The information complete local skeleton learning and R0 use for a
triple. The conditioning set is wholly inside the focal region. -/
def LocalR0 (G : MixedGraph n) (target x v y : Fin n) : Prop :=
  LocallyAdjacent G target x v ∧ LocallyAdjacent G target v y ∧
    ∃ S : Fin n → Bool, S x = false ∧ S y = false ∧ S v = false ∧
      (∀ w, S w = true → blanketRegion G target w = true) ∧
      ¬ G.WalkConnected (· == x) (· == y) S

abbrev MaximalOracleSkeleton (G : MixedGraph n) :=
  ∀ u v, oracleAdjacent G u v = true → ∃ a b, G.edge u a v b = true

/-- Theorem 3, V1 forward implication from local R0 data. The X–T
skeleton decision may be stored with T as its first endpoint. -/
theorem centered_local_collider {G : MixedGraph n} {t x y : Fin n}
    (maximal : MaximalOracleSkeleton G) (tNeX : t ≠ x) (tNeY : t ≠ y) (xNeY : x ≠ y)
    (left : LocallyAdjacent G t t x) (right : LocallyAdjacent G t t y)
    {S : Fin n → Bool} (freeX : S x = false) (freeY : S y = false) (freeT : S t = false)
    (separated : ¬ G.WalkConnected (· == x) (· == y) S) :
    UnshieldedCollider G x t y := by
  obtain ⟨p, a, leftEdge⟩ := maximal t x ((target_local_adjacency_iff G tNeX).mp left)
  obtain ⟨b, q, rightEdge⟩ := maximal t y ((target_local_adjacency_iff G tNeY).mp right)
  have reverseLeft := (G.symmetric t p x a).symm.trans leftEdge
  obtain ⟨rfl, rfl⟩ := collider_of_separator_omitting_middle reverseLeft rightEdge freeT separated
  exact ⟨oracle_nonadjacent_of_separator G xNeY freeX freeY separated, a, q, reverseLeft, rightEdge⟩

/-- The forward V2 implication of Theorem 3. Local arrowheads at X
give the two full-MAG nonancestral relations via the marginal-PAG
interpretation. -/
theorem off_center_local_collider {G : MixedGraph n} {rank : Fin n → Nat}
    (strict : RankStrict G rank) (noLines : ∀ u v, G.edge u false v false = false)
    (maximal : MaximalOracleSkeleton G)
    {t x y : Fin n} (tNeX : t ≠ x) (xNeY : x ≠ y) (tNeY : t ≠ y)
    (nonancestorT : ¬ IsAncestor G x t) (nonancestorY : ¬ IsAncestor G x y)
    (localR0 : LocalR0 G t t x y) : UnshieldedCollider G t x y := by
  obtain ⟨left, right, S, freeT, freeY, freeX, _, separated⟩ := localR0
  obtain ⟨p, a, leftEdge⟩ := maximal t x ((target_local_adjacency_iff G tNeX).mp left)
  have headAtX : a = true := by
    cases a
    · cases p
      · exact (Bool.false_ne_true ((noLines t x).symm.trans leftEdge)).elim
      · exact (nonancestorT
          (.parent ((G.symmetric t true x false).symm.trans leftEdge)
            (.conditioned (by simp)))).elim
    · rfl
  subst a
  obtain ⟨b, q, rightEdge⟩ := maximal x y (off_center_adjacency strict noLines leftEdge xNeY
    nonancestorY right)
  obtain ⟨_, rfl⟩ := collider_of_separator_omitting_middle leftEdge rightEdge freeX separated
  exact ⟨oracle_nonadjacent_of_separator G tNeY freeT freeY separated, p, q, leftEdge, rightEdge⟩

/-- The reverse V2 implication. Both adjacencies survive restriction
to a local separator search, and an admissible outside separator exists
and omits X. -/
theorem off_center_collider_local_r0 {G : MixedGraph n} {t x y : Fin n}
    (tNeY : t ≠ y) (collider : UnshieldedCollider G t x y) :
    LocalR0 G t t x y := by
  obtain ⟨unshielded, atT, atY, left, right⟩ := collider
  exact ⟨locally_adjacent_of_edge left, locally_adjacent_of_edge right,
    off_center_collider_has_local_separator tNeY left right unshielded⟩

end

end OpenCausalScience.Papers.LiuEtAl2026MILCS.LocalColliders
