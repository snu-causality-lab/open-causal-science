module
public import OpenCausalScience.Papers.FoygelEtAl2012.HalfTrekCriterion

/-! # The flow network of Theorem 8

[Foygel, Draisma and Drton (2012)](https://arxiv.org/abs/1107.5552), arXiv:1107.5552v2,
§6.2 ([pp. 19–21](https://arxiv.org/pdf/1107.5552v2#page=19)) and Theorem 8: a mixed
graph is HTC-infinite-to-one exactly when the network `G_flow` has maximum flow smaller
than `|D|`.

All nodes other than the source and the sink have capacity one, and all edges have
infinite capacity. A flow of integer size `k` is represented by `k` paths from the source to
the sink with pairwise disjoint internal nodes. That this describes the maximum flow uses
the existence of an integral maximum flow and its decomposition into paths (Ford and
Fulkerson), which is not formalized.

Proved here: a family that refutes the condition of Theorem 2 gives `|D|` disjoint paths;
conversely, every path is the image of a half-trek, and `|D|` disjoint paths give such a
family. Hence a graph is HTC-infinite-to-one exactly when no `|D|` disjoint paths exist
(`infiniteToOne_iff_no_flow`). No flow exceeds `|D|`, and a set of internal nodes met by
every path bounds the size of a flow. The complexity bound of Theorem 8 is not formalized.
-/

namespace OpenCausalScience.Papers.FoygelEtAl2012.MaxFlow

open OpenCausalScience
open OpenCausalScience.Papers.FoygelEtAl2012.HalfTrekCriterion

@[expose] public section

variable {m : Nat}

/-- Internal nodes of `G_flow`: `left a b` with `a < b` is `L{a, b}` and `right v w` is
`R_v(w)`. Nodes `left a b` with `a ≥ b` or `a ↔ b` have no incoming edge. -/
inductive FlowNode (m : Nat) where
  | left (a b : Fin m)
  | right (v w : Fin m)
  deriving DecidableEq

/-- `L{v, w}`, written with the smaller node first. -/
def pairNode (v w : Fin m) : FlowNode m := if v < w then .left v w else .left w v

/-- Edges `s → L{a, b}` for distinct `a`, `b` that are not siblings. -/
def fromSource (G : MixedGraph m) : FlowNode m → Bool
  | .left a b => decide (a < b) && !G.edge a true b true
  | .right _ _ => false

/-- Edges `R_v(w) → t` for `w ∈ pa(v)`. -/
def toSink (G : MixedGraph m) : FlowNode m → Bool
  | .left _ _ => false
  | .right v w => G.edge w false v true

/-- Edges `L{v, w} → R_v(w)`, `L{v, w} → R_v(u)` for `w ↔ u`, and `R_v(w) → R_v(u)` for
`w → u`. -/
def flowEdge (G : MixedGraph m) : FlowNode m → FlowNode m → Bool
  | .left a b, .right v u => decide (a < b) && !G.edge a true b true &&
      ((v == a && (u == b || G.edge b true u true)) || (v == b && (u == a || G.edge a true u true)))
  | .right v w, .right v' u => v == v' && G.edge w false u true
  | _, _ => false

/-- A walk through internal nodes that ends with an edge into the sink. -/
inductive ToSink (G : MixedGraph m) : List (FlowNode m) → Prop
  | last {a : FlowNode m} : toSink G a = true → ToSink G [a]
  | cons {a b : FlowNode m} {rest : List (FlowNode m)} :
      flowEdge G a b = true → ToSink G (b :: rest) → ToSink G (a :: b :: rest)

/-- A path from the source to the sink, listed by its internal nodes. -/
def FlowPath (G : MixedGraph m) (p : List (FlowNode m)) : Prop :=
  ∃ a rest, p = a :: rest ∧ fromSource G a = true ∧ ToSink G p

/-- `k` source-to-sink paths with pairwise disjoint internal nodes: an integral flow of
size `k` for unit node capacities. -/
def FlowOfSize (G : MixedGraph m) (k : Nat) : Prop :=
  ∃ paths : List (List (FlowNode m)), paths.length = k ∧ (∀ p ∈ paths, FlowPath G p) ∧
    paths.Pairwise fun p q => ∀ a ∈ p, a ∉ q

/-- The parents of `v`, in increasing order. -/
def parentList (G : MixedGraph m) (v : Fin m) : List (Fin m) :=
  (List.finRange m).filter fun k => G.edge k false v true

theorem mem_parentList {G : MixedGraph m} {v k : Fin m} :
    k ∈ parentList G v ↔ Directed G k v := by
  simp [parentList]

/-- `|D| = Σ_v |pa(v)|`. -/
def edgeCount (G : MixedGraph m) : Nat :=
  ((List.finRange m).flatMap fun v => parentList G v).length

/-! ## Paths from half-treks -/

/-- The network path of a half-trek from `y` to a parent of `v` with right side `right`. -/
def encodePath (v y : Fin m) (right : List (Fin m)) : List (FlowNode m) :=
  pairNode v y :: right.map (FlowNode.right v)

theorem pairNode_eq {v y v' y' : Fin m} (h : pairNode v y = pairNode v' y') :
    (v = v' ∧ y = y') ∨ (v = y' ∧ y = v') := by
  unfold pairNode at h
  by_cases first : v < y <;> by_cases second : v' < y' <;>
    simp only [first, second, ↓reduceIte, FlowNode.left.injEq] at h
  · exact .inl h
  · exact .inr h
  · exact .inr ⟨h.2, h.1⟩
  · exact .inl ⟨h.2, h.1⟩

theorem mem_encodePath {v y : Fin m} {right : List (Fin m)} {a : FlowNode m} :
    a ∈ encodePath v y right ↔ a = pairNode v y ∨ ∃ u ∈ right, a = .right v u := by
  simp only [encodePath, List.mem_cons, List.mem_map]
  constructor
  · rintro (h | ⟨u, hu, rfl⟩)
    · exact .inl h
    · exact .inr ⟨u, hu, rfl⟩
  · rintro (h | ⟨u, hu, rfl⟩)
    · exact .inl h
    · exact .inr ⟨u, hu, rfl⟩

private theorem pairNode_ne_right {v y a b : Fin m} : pairNode v y ≠ .right a b := by
  unfold pairNode
  split <;> intro h <;> cases h

private theorem edge_false_of_not {G : MixedGraph m} {a b : Fin m} (h : ¬ Bidirected G a b) :
    G.edge a true b true = false := by
  cases e : G.edge a true b true
  · rfl
  · exact absurd e h

private theorem lt_of_not_lt {a b : Fin m} (different : a ≠ b) (notLt : ¬ b < a) : a < b := by
  rw [Fin.lt_def] at notLt ⊢
  have : a.val ≠ b.val := fun h => different (Fin.ext h)
  omega

theorem pairNode_fromSource {G : MixedGraph m} {v y : Fin m} (different : y ≠ v)
    (notSibling : ¬ Bidirected G y v) : fromSource G (pairNode v y) = true := by
  have e1 : G.edge y true v true = false := edge_false_of_not notSibling
  have e2 : G.edge v true y true = false := by rw [G.symmetric]; exact e1
  unfold pairNode
  by_cases lt : v < y
  · simp [lt, fromSource, e2]
  · simp [lt, fromSource, lt_of_not_lt different lt, e1]

theorem pairNode_edge_top {G : MixedGraph m} {v y : Fin m} (different : y ≠ v)
    (notSibling : ¬ Bidirected G y v) : flowEdge G (pairNode v y) (.right v y) = true := by
  have e1 : G.edge y true v true = false := edge_false_of_not notSibling
  have e2 : G.edge v true y true = false := by rw [G.symmetric]; exact e1
  unfold pairNode
  by_cases lt : v < y
  · simp [lt, flowEdge, e2]
  · simp [lt, flowEdge, lt_of_not_lt different lt, e1]

theorem pairNode_edge_sibling {G : MixedGraph m} {v y z : Fin m} (different : y ≠ v)
    (notSibling : ¬ Bidirected G y v) (sibling : Bidirected G y z) :
    flowEdge G (pairNode v y) (.right v z) = true := by
  have e1 : G.edge y true v true = false := edge_false_of_not notSibling
  have e2 : G.edge v true y true = false := by rw [G.symmetric]; exact e1
  have e3 : G.edge y true z true = true := sibling
  unfold pairNode
  by_cases lt : v < y
  · simp [lt, flowEdge, e2, e3]
  · simp [lt, flowEdge, lt_of_not_lt different lt, e1, e3]

theorem route_head {G : MixedGraph m} {a b : Fin m} {l : List (Fin m)}
    (route : DirectedRoute G a l b) : ∃ rest, l = a :: rest := by
  cases route with
  | single => exact ⟨[], rfl⟩
  | cons _ _ => exact ⟨_, rfl⟩

theorem route_toSink {G : MixedGraph m} {v z k : Fin m} {l : List (Fin m)}
    (route : DirectedRoute G z l k) (parent : Directed G k v) :
    ToSink G (l.map (FlowNode.right v)) := by
  induction route with
  | single _ => exact .last parent
  | @cons u w _ rest edge tail ih =>
    obtain ⟨rest', rfl⟩ := route_head tail
    exact .cons (by simpa [flowEdge] using edge) (ih parent)

theorem encodePath_flowPath {G : MixedGraph m} {v y k : Fin m} {right : List (Fin m)}
    (different : y ≠ v) (notSibling : ¬ Bidirected G y v) (trek : HalfTrek G y k right)
    (parent : Directed G k v) : FlowPath G (encodePath v y right) := by
  refine ⟨_, _, rfl, pairNode_fromSource different notSibling, ?_⟩
  rcases trek with route | ⟨z, sibling, route⟩
  · obtain ⟨rest, rfl⟩ := route_head route
    exact .cons (pairNode_edge_top different notSibling) (route_toSink route parent)
  · obtain ⟨rest, rfl⟩ := route_head route
    exact .cons (pairNode_edge_sibling different notSibling sibling) (route_toSink route parent)

private theorem parentList_nodup (G : MixedGraph m) (v : Fin m) : (parentList G v).Nodup :=
  List.Pairwise.sublist List.filter_sublist (List.nodup_finRange m)

/-- Theorem 8, one direction: a family of sets satisfying the half-trek criterion with no
pair `v ∈ Y_w`, `w ∈ Y_v` gives `|D|` network paths with disjoint internal nodes. -/
theorem flow_of_family {G : MixedGraph m} (Y : Fin m → Fin m → Prop)
    (htc : ∀ v, SatisfiesHTC G v (Y v)) (noPair : ∀ v w, ¬ (Y w v ∧ Y v w)) :
    FlowOfSize G (edgeCount G) := by
  have sys : ∀ v, HalfTrekSystem G v (Y v) := fun v => Classical.choice (htc v).2
  have outside : ∀ v k, Directed G k v → (sys v).source k ≠ v ∧
      ¬ Bidirected G ((sys v).source k) v ∧ Y v ((sys v).source k) := by
    intro v k hk
    have hy : Y v ((sys v).source k) := ((sys v).image _).mpr ⟨k, hk, rfl⟩
    exact ⟨((htc v).1 _ hy).1, ((htc v).1 _ hy).2, hy⟩
  let path : Fin m → Fin m → List (FlowNode m) := fun v k =>
    encodePath v ((sys v).source k) ((sys v).right k)
  refine ⟨(List.finRange m).flatMap fun v => (parentList G v).map (path v), ?_, ?_, ?_⟩
  · simp [edgeCount, List.length_flatMap]
  · intro p hp
    obtain ⟨v, _, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    have parent := mem_parentList.mp hk
    obtain ⟨different, notSibling, _⟩ := outside v k parent
    exact encodePath_flowPath different notSibling ((sys v).halfTrek k parent) parent
  · refine List.pairwise_flatMap.mpr ⟨fun v _ => ?_, ?_⟩
    · refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ (parentList_nodup G v))
      intro k k' hk hk' different a ha ha'
      have parent := mem_parentList.mp hk
      have parent' := mem_parentList.mp hk'
      rcases mem_encodePath.mp ha with same | ⟨u, hu, rfl⟩ <;>
        rcases mem_encodePath.mp ha' with same' | ⟨u', hu', same'⟩
      · rcases pairNode_eq (same.symm.trans same') with ⟨_, sources⟩ | ⟨_, back⟩
        · exact different ((sys v).sources_distinct k k' parent parent' sources)
        · exact (outside v k parent).1 back
      · exact pairNode_ne_right (same.symm.trans same')
      · exact pairNode_ne_right same'.symm
      · cases same'
        exact (sys v).rights_disjoint k k' parent parent' different u hu hu'
    · refine List.Pairwise.imp ?_ (List.nodup_finRange m)
      intro v v' different p hp q hq a ha ha'
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
      obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hq
      have parent := mem_parentList.mp hk
      have parent' := mem_parentList.mp hk'
      rcases mem_encodePath.mp ha with same | ⟨u, _, rfl⟩ <;>
        rcases mem_encodePath.mp ha' with same' | ⟨u', _, same'⟩
      · rcases pairNode_eq (same.symm.trans same') with ⟨equal, _⟩ | ⟨first, second⟩
        · exact different equal
        · apply noPair v v'
          refine ⟨?_, ?_⟩
          · have := (outside v' k' parent').2.2
            rwa [← first] at this
          · have := (outside v k parent).2.2
            rwa [second] at this
      · exact pairNode_ne_right (same.symm.trans same')
      · exact pairNode_ne_right same'.symm
      · cases same'
        exact different rfl

/-- Theorem 8, one direction: if no flow reaches `|D|`, the graph is HTC-infinite-to-one. -/
theorem infiniteToOne_of_no_flow {G : MixedGraph m} (small : ¬ FlowOfSize G (edgeCount G)) :
    HTCInfiniteToOne G := by
  intro Y
  apply Classical.byContradiction
  intro neither
  apply small
  refine flow_of_family Y (fun v => ?_) (fun v w pair => neither (.inr ⟨v, w, pair⟩))
  apply Classical.byContradiction
  intro notHTC
  exact neither (.inl ⟨v, notHTC⟩)

/-- An HTC-identifiable graph has a flow of size `|D|`. -/
theorem flow_of_identifiable {G : MixedGraph m} (h : HTCIdentifiable G) :
    FlowOfSize G (edgeCount G) :=
  Classical.byContradiction fun small =>
    not_infiniteToOne_of_identifiable h (infiniteToOne_of_no_flow small)

/-! ## Half-treks from paths -/

theorem pairNode_comm (v w : Fin m) : pairNode v w = pairNode w v := by
  rcases Nat.lt_trichotomy v.val w.val with lt | eq | gt
  · have first : v < w := lt
    have second : ¬ w < v := fun h => Nat.lt_asymm lt h
    simp [pairNode, first, second]
  · have same : v = w := Fin.ext eq
    subst same
    rfl
  · have first : ¬ v < w := fun h => Nat.lt_asymm gt h
    have second : w < v := gt
    simp [pairNode, first, second]

theorem route_mem_last {G : MixedGraph m} {a b : Fin m} {l : List (Fin m)}
    (route : DirectedRoute G a l b) : b ∈ l := by
  induction route with
  | single v => simp
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

theorem route_getLast {G : MixedGraph m} {a b : Fin m} {l : List (Fin m)} {α : Type}
    (f : Fin m → α) (route : DirectedRoute G a l b) : (l.map f).getLast? = some (f b) := by
  induction route with
  | single v => rfl
  | cons _ tail ih =>
    obtain ⟨rest, rfl⟩ := route_head tail
    simpa [List.getLast?_cons_cons] using ih

theorem halfTrek_route {G : MixedGraph m} {y k : Fin m} {right : List (Fin m)}
    (trek : HalfTrek G y k right) : ∃ z, DirectedRoute G z right k := by
  rcases trek with route | ⟨z, _, route⟩
  · exact ⟨y, route⟩
  · exact ⟨z, route⟩

theorem encodePath_getLast {G : MixedGraph m} {v y k : Fin m} {right : List (Fin m)}
    (trek : HalfTrek G y k right) : (encodePath v y right).getLast? = some (.right v k) := by
  obtain ⟨z, route⟩ := halfTrek_route trek
  obtain ⟨rest, rfl⟩ := route_head route
  have last := route_getLast (FlowNode.right v) route
  simpa [encodePath, List.getLast?_cons_cons] using last

theorem mem_encodePath_last {G : MixedGraph m} {v y k : Fin m} {right : List (Fin m)}
    (trek : HalfTrek G y k right) : FlowNode.right v k ∈ encodePath v y right := by
  obtain ⟨z, route⟩ := halfTrek_route trek
  exact mem_encodePath.mpr (.inr ⟨k, route_mem_last route, rfl⟩)

private theorem toSink_decode {G : MixedGraph m} {l : List (FlowNode m)} (path : ToSink G l) :
    ∀ {v z : Fin m} {rest : List (FlowNode m)}, l = .right v z :: rest →
      ∃ k route, l = route.map (FlowNode.right v) ∧ DirectedRoute G z route k ∧
        Directed G k v := by
  induction path with
  | @last a sink =>
    intro v z rest same
    simp only [List.cons.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨z, [z], rfl, .single z, sink⟩
  | @cons a b rest edge tail ih =>
    intro v z rest' same
    simp only [List.cons.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    cases b with
    | left _ _ => simp [flowEdge] at edge
    | right v' u =>
      simp only [flowEdge, Bool.and_eq_true, beq_iff_eq] at edge
      obtain ⟨rfl, step⟩ := edge
      obtain ⟨k, route, eq, walk, parent⟩ := ih rfl
      exact ⟨k, z :: route, by rw [List.map_cons, ← eq], .cons step walk, parent⟩

/-- Every network path is the path of a half-trek: it enters through `L{v, y}`, with
`y ≠ v` not a sibling of `v`, and continues inside the copy `R_v(·)` along the right side of a
half-trek from `y` to a parent of `v`. -/
theorem flowPath_decode {G : MixedGraph m} {p : List (FlowNode m)} (path : FlowPath G p) :
    ∃ v y k right, p = encodePath v y right ∧ y ≠ v ∧ ¬ Bidirected G y v ∧
      HalfTrek G y k right ∧ Directed G k v := by
  obtain ⟨a, rest, rfl, source, sink⟩ := path
  cases a with
  | right _ _ => simp [fromSource] at source
  | left x x' =>
    simp only [fromSource, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at source
    obtain ⟨lt, notSibling⟩ := source
    have notSibling' : G.edge x' true x true = false := by rw [G.symmetric]; exact notSibling
    have different : x ≠ x' := fun h => Nat.lt_irrefl x.val (h ▸ lt)
    cases sink with
    | last sink => simp [toSink] at sink
    | @cons _ b rest edge tail =>
      cases b with
      | left _ _ => simp [flowEdge] at edge
      | right v z =>
        obtain ⟨k, route, eq, walk, parent⟩ := toSink_decode tail rfl
        simp only [flowEdge, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
          Bool.not_eq_true'] at edge
        obtain ⟨_, (⟨rfl, top | sibling⟩ | ⟨rfl, top | sibling⟩)⟩ := edge
        · subst top
          refine ⟨v, z, k, route, ?_, Ne.symm different, ?_, .inl walk, parent⟩
          · simp [encodePath, pairNode, lt, eq]
          · simp [notSibling']
        · refine ⟨v, x', k, route, ?_, Ne.symm different, ?_, .inr ⟨z, sibling, walk⟩, parent⟩
          · simp [encodePath, pairNode, lt, eq]
          · simp [notSibling']
        · subst top
          have notLt : ¬ v < z := fun h => Nat.lt_asymm lt h
          refine ⟨v, z, k, route, ?_, different, ?_, .inl walk, parent⟩
          · simp [encodePath, pairNode, notLt, eq]
          · simp [notSibling]
        · have notLt : ¬ v < x := fun h => Nat.lt_asymm lt h
          refine ⟨v, x, k, route, ?_, different, ?_, .inr ⟨z, sibling, walk⟩, parent⟩
          · simp [encodePath, pairNode, notLt, eq]
          · simp [notSibling]

private theorem eq_of_common {α : Type} : ∀ {l : List (List α)},
    l.Pairwise (fun p q => ∀ a ∈ p, a ∉ q) → ∀ {p q : List α} {a : α},
      p ∈ l → q ∈ l → a ∈ p → a ∈ q → p = q
  | [], _, _, _, _, hp, _, _, _ => by simp at hp
  | _ :: _, disjoint, _, _, a, hp, hq, ha, ha' => by
    rw [List.pairwise_cons] at disjoint
    rcases List.mem_cons.mp hp with rfl | inRest <;>
      rcases List.mem_cons.mp hq with rfl | inRest'
    · rfl
    · exact absurd ha' (disjoint.1 _ inRest' a ha)
    · exact absurd ha (disjoint.1 _ inRest a ha')
    · exact eq_of_common disjoint.2 inRest inRest' ha ha'

private theorem cover_of_length {α β : Type} [DecidableEq β] (E : α → β → Prop)
    (R : α → α → Prop) (separate : ∀ p q s s', R p q → E p s → E q s' → s ≠ s') :
    ∀ (P : List α) (S : List β), P.Pairwise R → (∀ p ∈ P, ∃ s ∈ S, E p s) →
      S.length ≤ P.length → ∀ s ∈ S, ∃ p ∈ P, E p s
  | [], _, _, _, short, _, hs => by
    have := List.length_pos_of_mem hs
    simp only [List.length_nil] at short
    omega
  | p :: rest, S, pairwise, hits, short, s, hs => by
    rw [List.pairwise_cons] at pairwise
    obtain ⟨s0, hs0, e0⟩ := hits p (by simp)
    by_cases same : s = s0
    · exact ⟨p, by simp, same ▸ e0⟩
    · have restHits : ∀ q ∈ rest, ∃ s' ∈ S.erase s0, E q s' := by
        intro q hq
        obtain ⟨s', hs', e'⟩ := hits q (by simp [hq])
        exact ⟨s', (List.mem_erase_of_ne (separate p q s0 s' (pairwise.1 q hq) e0 e').symm).mpr hs',
          e'⟩
      have shorter : (S.erase s0).length ≤ rest.length := by
        rw [List.length_erase_of_mem hs0]
        simp only [List.length_cons] at short
        omega
      obtain ⟨q, hq, e⟩ := cover_of_length E R separate rest (S.erase s0) pairwise.2 restHits
        shorter s ((List.mem_erase_of_ne same).mpr hs)
      exact ⟨q, by simp [hq], e⟩

/-- Theorem 8, other direction: `|D|` paths with disjoint internal nodes give a family of
sets satisfying the half-trek criterion with no pair `v ∈ Y_w`, `w ∈ Y_v`. -/
theorem family_of_flow {G : MixedGraph m} (flow : FlowOfSize G (edgeCount G)) :
    ∃ Y : Fin m → Fin m → Prop, (∀ v, SatisfiesHTC G v (Y v)) ∧ ∀ v w, ¬ (Y w v ∧ Y v w) := by
  obtain ⟨paths, length, valid, disjoint⟩ := flow
  let sinks : List (FlowNode m) :=
    (List.finRange m).flatMap fun v => (parentList G v).map (FlowNode.right v)
  have mem_sinks : ∀ {v k : Fin m}, Directed G k v → FlowNode.right v k ∈ sinks := fun parent =>
    List.mem_flatMap.mpr ⟨_, List.mem_finRange _, List.mem_map.mpr ⟨_, mem_parentList.mpr parent, rfl⟩⟩
  let ends : List (FlowNode m) → FlowNode m → Prop := fun p s => ∃ v k y right,
    s = .right v k ∧ p = encodePath v y right ∧ y ≠ v ∧ ¬ Bidirected G y v ∧
      HalfTrek G y k right ∧ Directed G k v
  have covered := cover_of_length ends (fun p q => ∀ a ∈ p, a ∉ q)
    (by
      rintro p q s s' apart ⟨v, k, y, right, rfl, rfl, -, -, trek, -⟩
        ⟨v', k', y', right', rfl, rfl, -, -, trek', -⟩ same
      exact apart _ (mem_encodePath_last trek) (same ▸ mem_encodePath_last trek'))
    paths sinks disjoint
    (by
      intro p hp
      obtain ⟨v, y, k, right, rfl, different, notSibling, trek, parent⟩ :=
        flowPath_decode (valid p hp)
      exact ⟨_, mem_sinks parent, v, k, y, right, rfl, rfl, different, notSibling, trek, parent⟩)
    (by simp [sinks, length, edgeCount, List.length_flatMap])
  have pick : ∀ v k, ∃ (y : Fin m) (right : List (Fin m)), Directed G k v →
      (∃ p ∈ paths, p = encodePath v y right) ∧ y ≠ v ∧ ¬ Bidirected G y v ∧
        HalfTrek G y k right := by
    intro v k
    by_cases parent : Directed G k v
    · obtain ⟨p, hp, v', k', y, right, same, rfl, different, notSibling, trek, _⟩ :=
        covered _ (mem_sinks parent)
      cases same
      exact ⟨y, right, fun _ => ⟨⟨_, hp, rfl⟩, different, notSibling, trek⟩⟩
    · exact ⟨v, [], fun h => absurd h parent⟩
  let source : Fin m → Fin m → Fin m := fun v k => Classical.choose (pick v k)
  let right : Fin m → Fin m → List (Fin m) := fun v k =>
    Classical.choose (Classical.choose_spec (pick v k))
  have spec : ∀ v k, Directed G k v →
      (∃ p ∈ paths, p = encodePath v (source v k) (right v k)) ∧ source v k ≠ v ∧
        ¬ Bidirected G (source v k) v ∧ HalfTrek G (source v k) k (right v k) :=
    fun v k => Classical.choose_spec (Classical.choose_spec (pick v k))
  have sameEnd : ∀ {v v' k k' : Fin m}, Directed G k v → Directed G k' v' →
      ∀ a, a ∈ encodePath v (source v k) (right v k) →
        a ∈ encodePath v' (source v' k') (right v' k') → v = v' ∧ k = k' := by
    intro v v' k k' parent parent' a ha ha'
    obtain ⟨⟨p, hp, rfl⟩, -, -, trek⟩ := spec v k parent
    obtain ⟨⟨p', hp', rfl⟩, -, -, trek'⟩ := spec v' k' parent'
    have same := eq_of_common disjoint hp hp' ha ha'
    have last := encodePath_getLast (v := v) trek
    rw [same, encodePath_getLast trek'] at last
    simp only [Option.some.injEq, FlowNode.right.injEq] at last
    exact ⟨last.1.symm, last.2.symm⟩
  refine ⟨fun v w => ∃ k, Directed G k v ∧ source v k = w, fun v => ⟨?_, ⟨?_⟩⟩, ?_⟩
  · rintro w ⟨k, parent, rfl⟩
    exact ⟨(spec v k parent).2.1, (spec v k parent).2.2.1⟩
  · refine
      { source := source v
        right := right v
        halfTrek := fun k parent => (spec v k parent).2.2.2
        sources_distinct := fun k k' parent parent' same => ?_
        rights_disjoint := fun k k' parent parent' different u hu hu' => ?_
        image := fun w => Iff.rfl }
    · refine (sameEnd parent parent' (pairNode v (source v k)) (by simp [encodePath]) ?_).2
      rw [same]
      simp [encodePath]
    · exact different (sameEnd parent parent' (.right v u)
        (mem_encodePath.mpr (.inr ⟨u, hu, rfl⟩)) (mem_encodePath.mpr (.inr ⟨u, hu', rfl⟩))).2
  · rintro v w ⟨⟨k, parent, hv⟩, ⟨k', parent', hw⟩⟩
    have apart := (spec w k parent).2.1
    rw [hv] at apart
    refine apart (sameEnd parent' parent (pairNode v w) ?_ ?_).1
    · rw [← hw]
      simp [encodePath]
    · rw [← hv, pairNode_comm]
      simp [encodePath]

/-- Theorem 8 for integral flows: a mixed graph is HTC-infinite-to-one exactly when there
are no `|D|` source-to-sink paths with disjoint internal nodes. -/
theorem infiniteToOne_iff_no_flow {G : MixedGraph m} :
    HTCInfiniteToOne G ↔ ¬ FlowOfSize G (edgeCount G) := by
  refine ⟨fun infinite flow => ?_, infiniteToOne_of_no_flow⟩
  obtain ⟨Y, htc, noPair⟩ := family_of_flow flow
  exact not_infiniteToOne_of_family Y htc noPair infinite

/-! ## Upper bounds from cuts -/

private theorem length_le_of_hitting {α : Type} [DecidableEq α] :
    ∀ (paths : List (List α)) (cut : List α), paths.Pairwise (fun p q => ∀ a ∈ p, a ∉ q) →
      (∀ p ∈ paths, ∃ a ∈ p, a ∈ cut) → paths.length ≤ cut.length
  | [], _, _, _ => Nat.zero_le _
  | p :: rest, cut, disjoint, hits => by
    rw [List.pairwise_cons] at disjoint
    obtain ⟨a, hap, hac⟩ := hits p (by simp)
    have restHits : ∀ q ∈ rest, ∃ b ∈ q, b ∈ cut.erase a := by
      intro q hq
      obtain ⟨b, hbq, hbc⟩ := hits q (by simp [hq])
      refine ⟨b, hbq, (List.mem_erase_of_ne ?_).mpr hbc⟩
      rintro rfl
      exact disjoint.1 q hq b hap hbq
    have bound := length_le_of_hitting rest (cut.erase a) disjoint.2 restHits
    rw [List.length_erase_of_mem hac] at bound
    have positive : 0 < cut.length := List.length_pos_of_mem hac
    simp only [List.length_cons]
    omega

/-- A list of internal nodes met by every source-to-sink path bounds the size of a flow. -/
theorem flow_le_of_cut {G : MixedGraph m} (cut : List (FlowNode m))
    (blocks : ∀ p, FlowPath G p → ∃ a ∈ p, a ∈ cut) {k : Nat} (flow : FlowOfSize G k) :
    k ≤ cut.length := by
  obtain ⟨paths, rfl, valid, disjoint⟩ := flow
  exact length_le_of_hitting paths cut disjoint fun p hp => blocks p (valid p hp)

private theorem toSink_exists {G : MixedGraph m} {l : List (FlowNode m)} (path : ToSink G l) :
    ∃ a ∈ l, toSink G a = true := by
  induction path with
  | last sink => exact ⟨_, by simp, sink⟩
  | cons _ _ ih =>
    obtain ⟨a, ha, sink⟩ := ih
    exact ⟨a, by simp [ha], sink⟩

/-- No flow exceeds `|D|`: every path ends at a node `R_v(k)` with `k ∈ pa(v)`. -/
theorem flow_le_edgeCount {G : MixedGraph m} {k : Nat} (flow : FlowOfSize G k) :
    k ≤ edgeCount G := by
  have bound := flow_le_of_cut ((List.finRange m).flatMap fun v =>
    (parentList G v).map (FlowNode.right v)) ?_ flow
  · simpa [edgeCount, List.length_flatMap] using bound
  · rintro p ⟨_, _, _, _, path⟩
    obtain ⟨a, ha, sink⟩ := toSink_exists path
    refine ⟨a, ha, ?_⟩
    cases a with
    | left _ _ => simp [toSink] at sink
    | right v w =>
      exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
        List.mem_map.mpr ⟨w, mem_parentList.mpr sink, rfl⟩⟩

/-- All internal nodes. -/
def allNodes (m : Nat) : List (FlowNode m) :=
  (List.finRange m).flatMap fun a => (List.finRange m).flatMap fun b => [.left a b, .right a b]

theorem mem_allNodes (a : FlowNode m) : a ∈ allNodes m := by
  cases a <;> simp [allNodes]

/-- A decidable witness that `cut` meets every source-to-sink path: `reach` contains
every node outside `cut` entered from the source, is closed under edges between nodes
outside `cut`, and has no edge into the sink from a node outside `cut`. -/
abbrev CutWitness (G : MixedGraph m) (cut reach : List (FlowNode m)) : Prop :=
  (∀ a ∈ allNodes m, fromSource G a = true → a ∉ cut → a ∈ reach) ∧
    (∀ a ∈ reach, a ∉ cut → ∀ b ∈ allNodes m, flowEdge G a b = true → b ∉ cut → b ∈ reach) ∧
    (∀ a ∈ reach, a ∉ cut → toSink G a = false)

theorem blocks_of_witness {G : MixedGraph m} {cut reach : List (FlowNode m)}
    (h : CutWitness G cut reach) : ∀ p, FlowPath G p → ∃ a ∈ p, a ∈ cut := by
  obtain ⟨start, step, noSink⟩ := h
  rintro p ⟨a, rest, rfl, source, path⟩
  apply Classical.byContradiction
  intro none
  have key : ∀ {l : List (FlowNode m)}, ToSink G l → (∀ c ∈ l, c ∉ cut) →
      (∀ b, l.head? = some b → b ∈ reach) → False := by
    intro l walk
    induction walk with
    | @last b sink =>
      intro avoid inReach
      have blocked := noSink b (inReach b rfl) (avoid b (by simp))
      rw [blocked] at sink
      cases sink
    | @cons b c rest edge _ ih =>
      intro avoid inReach
      apply ih (fun d hd => avoid d (by simp [hd]))
      intro d hd
      simp only [List.head?_cons, Option.some.injEq] at hd
      subst hd
      exact step b (inReach b rfl) (avoid b (by simp)) _ (mem_allNodes _) edge
        (avoid _ (by simp))
  refine key path (fun c hc hcut => none ⟨c, hc, hcut⟩) fun b hb => ?_
  simp only [List.head?_cons, Option.some.injEq] at hb
  subst hb
  exact start _ (mem_allNodes _) source fun hcut => none ⟨_, by simp, hcut⟩

end

end OpenCausalScience.Papers.FoygelEtAl2012.MaxFlow
