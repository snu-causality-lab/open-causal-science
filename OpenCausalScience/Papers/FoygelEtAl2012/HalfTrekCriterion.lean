module
public import OpenCausalScience.Graph.DirectedMixedGraph

/-! # The half-trek criterion

[Foygel, Draisma and Drton (2012)](https://arxiv.org/abs/1107.5552), arXiv:1107.5552v2,
*Ann. Statist.* 40(3), 1682–1713. Half-treks ([p. 8](https://arxiv.org/pdf/1107.5552v2#page=8)),
systems with no sided intersection, `htr(v)`, Definition 4 and Theorem 1
([p. 9](https://arxiv.org/pdf/1107.5552v2#page=9)), Theorem 2 and the classes
HTC-identifiable, HTC-infinite-to-one and HTC-inconclusive
([p. 10](https://arxiv.org/pdf/1107.5552v2#page=10)), and Proposition 1
([p. 11](https://arxiv.org/pdf/1107.5552v2#page=11)).

A mixed graph is an OCS `MixedGraph`: `u → v` is the edge with marks tail and head, and
`u ↔ v` the edge with two heads. Directed cycles are allowed. Paths may repeat nodes, as in
the source. Only the graph conditions are formalized. The algebraic conclusions of
Theorems 1 and 2 (rational identifiability, a generically infinite-to-one
parametrization) are not.
-/

namespace OpenCausalScience.Papers.FoygelEtAl2012.HalfTrekCriterion

open OpenCausalScience

@[expose] public section

variable {m : Nat}

/-- The directed edge `u → v`. -/
abbrev Directed (G : MixedGraph m) (u v : Fin m) : Prop := G.edge u false v true = true

/-- The bidirected edge `u ↔ v`. -/
abbrev Bidirected (G : MixedGraph m) (u v : Fin m) : Prop := G.edge u true v true = true

theorem bidirected_symm {G : MixedGraph m} {u v : Fin m} (h : Bidirected G u v) :
    Bidirected G v u := by
  rw [Bidirected, G.symmetric]
  exact h

theorem not_directed_self {G : MixedGraph m} (v : Fin m) : ¬ Directed G v v := by
  rw [Directed, G.loop_free]
  exact Bool.false_ne_true

/-- A directed path from `a` to `b`, listed by its nodes; nodes may repeat. -/
inductive DirectedRoute (G : MixedGraph m) : Fin m → List (Fin m) → Fin m → Prop
  | single (v : Fin m) : DirectedRoute G v [v] v
  | cons {u w v : Fin m} {rest : List (Fin m)} :
      Directed G u w → DirectedRoute G w rest v → DirectedRoute G u (u :: rest) v

/-- A half-trek from `y` to `k` with right side `right`: a directed path from the top node
`y`, or a bidirected edge `y ↔ z` followed by a directed path from `z`. The left side is
`{y}`. The trivial trek from `k` to `k` is the first form with `right = [k]`. -/
def HalfTrek (G : MixedGraph m) (y k : Fin m) (right : List (Fin m)) : Prop :=
  DirectedRoute G y right k ∨ ∃ z, Bidirected G y z ∧ DirectedRoute G z right k

/-- A system of half-treks with no sided intersection from `Y` to the parents of `v`.
The parent `k` receives the half-trek from `source k` with right side `right k`. Distinct
sources make the left sides disjoint, and `image` makes `source` a bijection from the
parents onto `Y`, which is condition (i) of Definition 4. -/
structure HalfTrekSystem (G : MixedGraph m) (v : Fin m) (Y : Fin m → Prop) where
  source : Fin m → Fin m
  right : Fin m → List (Fin m)
  halfTrek : ∀ k, Directed G k v → HalfTrek G (source k) k (right k)
  sources_distinct : ∀ k k', Directed G k v → Directed G k' v → source k = source k' → k = k'
  rights_disjoint : ∀ k k', Directed G k v → Directed G k' v → k ≠ k' →
    ∀ u, u ∈ right k → u ∉ right k'
  image : ∀ w, Y w ↔ ∃ k, Directed G k v ∧ source k = w

/-- Definition 4: `Y` satisfies the half-trek criterion with respect to `v`. -/
def SatisfiesHTC (G : MixedGraph m) (v : Fin m) (Y : Fin m → Prop) : Prop :=
  (∀ w, Y w → w ≠ v ∧ ¬ Bidirected G w v) ∧ Nonempty (HalfTrekSystem G v Y)

/-- `w ∈ htr(v)`: `w` is neither `v` nor a sibling of `v`, and a half-trek leads from `v`
to `w`. -/
def InHtr (G : MixedGraph m) (v w : Fin m) : Prop :=
  w ≠ v ∧ ¬ Bidirected G v w ∧ ∃ right, HalfTrek G v w right

/-- The conditions of Theorem 1. The total order is represented by a rank; a strict rank
exists exactly when the relation `w ∈ Y_v ∩ htr(v)` has no cycle. -/
def HTCIdentifiable (G : MixedGraph m) : Prop :=
  ∃ (Y : Fin m → Fin m → Prop) (rank : Fin m → Nat), (∀ v, SatisfiesHTC G v (Y v)) ∧
    ∀ v w, Y v w → InHtr G v w → rank w < rank v

/-- The condition of Theorem 2: every family has a node whose set fails the half-trek
criterion, or a pair with `v ∈ Y_w` and `w ∈ Y_v`. -/
def HTCInfiniteToOne (G : MixedGraph m) : Prop :=
  ∀ Y : Fin m → Fin m → Prop, (∃ v, ¬ SatisfiesHTC G v (Y v)) ∨ ∃ v w, Y w v ∧ Y v w

/-- Neither the condition of Theorem 1 nor that of Theorem 2 holds. -/
def HTCInconclusive (G : MixedGraph m) : Prop :=
  ¬ HTCIdentifiable G ∧ ¬ HTCInfiniteToOne G

/-! ## General consequences -/

theorem route_snoc {G : MixedGraph m} {z k v : Fin m} {l : List (Fin m)}
    (route : DirectedRoute G z l k) (edge : Directed G k v) :
    DirectedRoute G z (l ++ [v]) v := by
  induction route with
  | single a => exact .cons edge (.single v)
  | cons first _ ih => exact .cons first (ih edge)

theorem halfTrek_snoc {G : MixedGraph m} {y k v : Fin m} {right : List (Fin m)}
    (h : HalfTrek G y k right) (edge : Directed G k v) : HalfTrek G y v (right ++ [v]) := by
  rcases h with route | ⟨z, bidirected, route⟩
  · exact .inl (route_snoc route edge)
  · exact .inr ⟨z, bidirected, route_snoc route edge⟩

/-- If `w` belongs to a set satisfying the half-trek criterion with respect to `v`, then
`v ∈ htr(w)`: the half-trek from `w` to a parent of `v` extends to `v`. -/
theorem htr_of_mem {G : MixedGraph m} {v w : Fin m} {Y : Fin m → Prop}
    (htc : SatisfiesHTC G v Y) (hw : Y w) : InHtr G w v := by
  obtain ⟨outside, ⟨sys⟩⟩ := htc
  obtain ⟨k, parent, same⟩ := (sys.image w).mp hw
  obtain ⟨different, notSibling⟩ := outside w hw
  refine ⟨Ne.symm different, notSibling, sys.right k ++ [v], ?_⟩
  rw [← same]
  exact halfTrek_snoc (sys.halfTrek k parent) parent

/-- The two conditions exclude each other: the family of Theorem 1 has no pair
`v ∈ Y_w`, `w ∈ Y_v`, since then `v ∈ htr(w)` and `w ∈ htr(v)` would force `v ≺ w ≺ v`. -/
theorem not_infiniteToOne_of_identifiable {G : MixedGraph m} (h : HTCIdentifiable G) :
    ¬ HTCInfiniteToOne G := by
  obtain ⟨Y, rank, htc, order⟩ := h
  intro infinite
  rcases infinite Y with ⟨v, notHTC⟩ | ⟨v, w, hwv, hvw⟩
  · exact notHTC (htc v)
  · have first := order v w hvw (htr_of_mem (htc w) hwv)
    have second := order w v hwv (htr_of_mem (htc v) hvw)
    omega

private theorem exists_least {α : Type} (rank : α → Nat) (S : α → Prop)
    (nonempty : ∃ v, S v) : ∃ v, S v ∧ ∀ u, S u → rank v ≤ rank u := by
  obtain ⟨v, hv⟩ := nonempty
  induction h : rank v using Nat.strongRecOn generalizing v with
  | ind k ih =>
    by_cases least : ∀ u, S u → rank v ≤ rank u
    · exact ⟨v, hv, least⟩
    · obtain ⟨u, hu, smaller⟩ : ∃ u, S u ∧ rank u < rank v := by
        apply Classical.byContradiction
        intro none
        exact least fun u hu => Nat.le_of_not_lt fun smaller => none ⟨u, hu, smaller⟩
      exact ih (rank u) (by omega) u hu rfl

/-- A nonempty set `S` such that every set satisfying the half-trek criterion for a node
`v ∈ S` meets `S ∩ htr(v)` rules out the condition of Theorem 1: no node of `S` can come
first in the order. -/
theorem not_identifiable_of_cover {G : MixedGraph m} (S : Fin m → Prop) (nonempty : ∃ v, S v)
    (cover : ∀ v, S v → ∀ Y, SatisfiesHTC G v Y → ∃ w, Y w ∧ S w ∧ InHtr G v w) :
    ¬ HTCIdentifiable G := by
  rintro ⟨Y, rank, htc, order⟩
  obtain ⟨v, hv, least⟩ := exists_least rank S nonempty
  obtain ⟨w, hw, hS, hhtr⟩ := cover v hv (Y v) (htc v)
  have smaller := order v w hw hhtr
  have notSmaller := least w hS
  omega

/-- A sufficient condition for `cover` at `v`: `v` has a parent, and every node other than
`v` and its siblings lies in `S ∩ htr(v)`. -/
theorem cover_of_outside {G : MixedGraph m} {S : Fin m → Prop} {v : Fin m}
    (parent : ∃ k, Directed G k v)
    (outside : ∀ w, w ≠ v → ¬ Bidirected G w v → S w ∧ InHtr G v w) :
    ∀ Y, SatisfiesHTC G v Y → ∃ w, Y w ∧ S w ∧ InHtr G v w := by
  rintro Y ⟨allowed, ⟨sys⟩⟩
  obtain ⟨k, hk⟩ := parent
  have hy : Y (sys.source k) := (sys.image _).mpr ⟨k, hk, rfl⟩
  obtain ⟨different, notSibling⟩ := allowed _ hy
  exact ⟨sys.source k, hy, outside _ different notSibling⟩

private theorem nodup_map_on {α β : Type} (f : α → β) : ∀ (l : List α),
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, injective, nodup => by
    rw [List.map_cons, List.nodup_cons]
    rw [List.nodup_cons] at nodup
    refine ⟨?_, nodup_map_on f l (fun x hx y hy => injective x (by simp [hx]) y (by simp [hy]))
      nodup.2⟩
    intro mem
    obtain ⟨b, hb, same⟩ := List.mem_map.mp mem
    exact nodup.1 ((injective b (by simp [hb]) a (by simp) same) ▸ hb)

/-- If `v` has more parents than there are nodes other than `v` and its siblings, no set
satisfies the half-trek criterion with respect to `v`. -/
theorem not_satisfiesHTC_of_parents {G : MixedGraph m} {v : Fin m} {Y : Fin m → Prop}
    (parents allowed : List (Fin m)) (nodup : parents.Nodup)
    (areParents : ∀ k ∈ parents, Directed G k v)
    (covers : ∀ w, w ≠ v → ¬ Bidirected G w v → w ∈ allowed)
    (many : allowed.length < parents.length) : ¬ SatisfiesHTC G v Y := by
  rintro ⟨outside, ⟨sys⟩⟩
  have sourcesNodup : (parents.map sys.source).Nodup := by
    refine nodup_map_on _ _ ?_ nodup
    intro k hk k' hk' same
    exact sys.sources_distinct k k' (areParents k hk) (areParents k' hk') same
  have within : parents.map sys.source ⊆ allowed := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    obtain ⟨different, notSibling⟩ := outside _ ((sys.image _).mpr ⟨k, areParents k hk, rfl⟩)
    exact covers _ different notSibling
  have bound := sourcesNodup.length_le_of_subset within
  rw [List.length_map] at bound
  omega

/-- Proposition 1: a simple acyclic mixed graph is HTC-identifiable. Acyclicity is given by
a rank that increases along directed edges, and simplicity by the absence of a bidirected
edge parallel to a directed edge. -/
theorem identifiable_of_simple_acyclic {G : MixedGraph m} (rank : Fin m → Nat)
    (acyclic : ∀ u v, Directed G u v → rank u < rank v)
    (simple : ∀ u v, Directed G u v → ¬ Bidirected G u v) : HTCIdentifiable G := by
  refine ⟨fun v w => Directed G w v, rank, fun v => ⟨fun w hw => ⟨?_, simple w v hw⟩, ⟨?_⟩⟩,
    fun v w hw _ => acyclic w v hw⟩
  · rintro rfl
    exact not_directed_self w hw
  · exact
      { source := id
        right := fun k => [k]
        halfTrek := fun k _ => .inl (.single k)
        sources_distinct := fun _ _ _ _ same => same
        rights_disjoint := fun _ _ _ _ different u hu hu' =>
          different ((List.mem_singleton.mp hu).symm.trans (List.mem_singleton.mp hu'))
        image := fun w => ⟨fun hw => ⟨w, hw, rfl⟩, fun ⟨_, hk, same⟩ => same ▸ hk⟩ }

/-! ## Checking given half-treks -/

/-- Whether `l` lists a directed path from `a` to `b`. -/
def isRoute (G : MixedGraph m) : Fin m → List (Fin m) → Fin m → Bool
  | _, [], _ => false
  | a, [x], b => a == x && x == b
  | a, x :: y :: rest, b => a == x && G.edge x false y true && isRoute G y (y :: rest) b

theorem isRoute_sound {G : MixedGraph m} :
    ∀ {a : Fin m} {l : List (Fin m)} {b : Fin m}, isRoute G a l b = true → DirectedRoute G a l b
  | _, [], _, h => by simp [isRoute] at h
  | _, [_], _, h => by
    simp only [isRoute, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .single _
  | _, _ :: _ :: _, _, h => by
    simp only [isRoute, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, edge⟩, tail⟩ := h
    exact .cons edge (isRoute_sound tail)

/-- Whether `right` is the right side of a half-trek from `y` to `k`. -/
def isHalfTrek (G : MixedGraph m) (y k : Fin m) : List (Fin m) → Bool
  | [] => false
  | z :: rest => (y == z || G.edge y true z true) && isRoute G z (z :: rest) k

theorem isHalfTrek_sound {G : MixedGraph m} {y k : Fin m} {right : List (Fin m)}
    (h : isHalfTrek G y k right = true) : HalfTrek G y k right := by
  cases right with
  | nil => simp [isHalfTrek] at h
  | cons z rest =>
    simp only [isHalfTrek, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨same | bidirected, route⟩ := h
    · subst same
      exact .inl (isRoute_sound route)
    · exact .inr ⟨z, bidirected, isRoute_sound route⟩

/-- A decidable description of a set satisfying the half-trek criterion with given
sources and right sides. -/
abbrev SystemWitness (G : MixedGraph m) (v : Fin m) (Y : Fin m → Bool)
    (source : Fin m → Fin m) (right : Fin m → List (Fin m)) : Prop :=
  (∀ w, Y w = true → w ≠ v ∧ ¬ Bidirected G w v) ∧
    (∀ k, Directed G k v → isHalfTrek G (source k) k (right k) = true) ∧
    (∀ k k', Directed G k v → Directed G k' v → k ≠ k' →
      source k ≠ source k' ∧ ∀ u ∈ right k, u ∉ right k') ∧
    (∀ w, Y w = true ↔ ∃ k, Directed G k v ∧ source k = w)

theorem satisfiesHTC_of_witness {G : MixedGraph m} {v : Fin m} {Y : Fin m → Bool}
    {source : Fin m → Fin m} {right : Fin m → List (Fin m)}
    (h : SystemWitness G v Y source right) : SatisfiesHTC G v (fun w => Y w = true) := by
  obtain ⟨outside, treks, disjoint, image⟩ := h
  refine ⟨outside, ⟨⟨source, right, fun k hk => isHalfTrek_sound (treks k hk), ?_,
    fun k k' hk hk' different => (disjoint k k' hk hk' different).2, image⟩⟩⟩
  intro k k' hk hk' same
  apply Classical.byContradiction
  intro different
  exact (disjoint k k' hk hk' different).1 same

/-- A family with no pair `v ∈ Y_w`, `w ∈ Y_v` whose sets all satisfy the half-trek
criterion refutes the condition of Theorem 2. -/
theorem not_infiniteToOne_of_family {G : MixedGraph m} (Y : Fin m → Fin m → Prop)
    (htc : ∀ v, SatisfiesHTC G v (Y v)) (noPair : ∀ v w, ¬ (Y w v ∧ Y v w)) :
    ¬ HTCInfiniteToOne G := by
  intro infinite
  rcases infinite Y with ⟨v, notHTC⟩ | ⟨v, w, pair⟩
  · exact notHTC (htc v)
  · exact noPair v w pair

/-- A decidable description of `cover_of_outside` for every node of `S`, with explicit
right sides `trek v w` of half-treks from `v` to `w`. -/
abbrev CoverWitness (G : MixedGraph m) (S : Fin m → Bool)
    (trek : Fin m → Fin m → List (Fin m)) : Prop :=
  ∀ v, S v = true → (∃ k, Directed G k v) ∧
    ∀ w, w ≠ v → ¬ Bidirected G w v → S w = true ∧ isHalfTrek G v w (trek v w) = true

theorem not_identifiable_of_witness {G : MixedGraph m} {S : Fin m → Bool}
    {trek : Fin m → Fin m → List (Fin m)} (nonempty : ∃ v, S v = true)
    (h : CoverWitness G S trek) : ¬ HTCIdentifiable G := by
  refine not_identifiable_of_cover (fun v => S v = true) nonempty fun v hv => ?_
  obtain ⟨parent, outside⟩ := h v hv
  refine cover_of_outside parent fun w different notSibling => ?_
  obtain ⟨hS, trekCheck⟩ := outside w different notSibling
  exact ⟨hS, different, fun hb => notSibling (bidirected_symm hb), _, isHalfTrek_sound trekCheck⟩

/-! ## Excluding half-treks -/

theorem route_mem_closed {G : MixedGraph m} {T : Fin m → Prop}
    (closed : ∀ a b, Directed G a b → T a → T b) {a b : Fin m} {l : List (Fin m)}
    (route : DirectedRoute G a l b) (ha : T a) : T b := by
  induction route with
  | single _ => exact ha
  | cons edge _ ih => exact ih (closed _ _ edge ha)

theorem route_source_closed {G : MixedGraph m} {T : Fin m → Prop}
    (closed : ∀ a b, Directed G a b → T b → T a) {a b : Fin m} {l : List (Fin m)}
    (route : DirectedRoute G a l b) (hb : T b) : T a := by
  induction route with
  | single _ => exact hb
  | cons edge _ ih => exact closed _ _ edge (ih hb)

/-- The source of a half-trek into a set closed under taking parents lies in the set or
is a sibling of a node in it. -/
theorem halfTrek_source {G : MixedGraph m} {T : Fin m → Prop}
    (closed : ∀ a b, Directed G a b → T b → T a) {y k : Fin m} {right : List (Fin m)}
    (h : HalfTrek G y k right) (hk : T k) : T y ∨ ∃ z, T z ∧ Bidirected G y z := by
  rcases h with route | ⟨z, bidirected, route⟩
  · exact .inl (route_source_closed closed route hk)
  · exact .inr ⟨z, route_source_closed closed route hk, bidirected⟩

/-- A half-trek from `v` ends in any set that contains `v` and its siblings and is closed
under taking children. -/
theorem halfTrek_target {G : MixedGraph m} {T : Fin m → Prop}
    (closed : ∀ a b, Directed G a b → T a → T b) {v w : Fin m} {right : List (Fin m)}
    (start : T v) (siblings : ∀ z, Bidirected G v z → T z) (h : HalfTrek G v w right) : T w := by
  rcases h with route | ⟨z, bidirected, route⟩
  · exact route_mem_closed closed route start
  · exact route_mem_closed closed route (siblings z bidirected)

end

end OpenCausalScience.Papers.FoygelEtAl2012.HalfTrekCriterion
