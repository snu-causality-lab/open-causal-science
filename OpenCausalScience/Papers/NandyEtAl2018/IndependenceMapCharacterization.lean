module
public import OpenCausalScience.Papers.NandyEtAl2018.OpenPaths
public import OpenCausalScience.Papers.Chickering2002.InclusionStructure
public import OpenCausalScience.Papers.Chickering2002.CommonSink

/-! # When one DAG fails to be an independence map of another

Nandy, Hauser and Maathuis, *High-dimensional consistency in score-based and
hybrid structure learning*, Ann. Statist. 46(6A), 2018,
[arXiv:1507.02608v6](https://arxiv.org/abs/1507.02608v6), Theorem 4.1
([p. 10](https://arxiv.org/pdf/1507.02608v6#page=10)). By Definition 2.2, `H`
is an independence map of `G` when `CI(H) ⊆ CI(G)`, which is
`Chickering2002.IndependenceMap G H`. Theorem 4.1 states that `H` is not an
independence map of `G` iff

1. `skeleton(G) ⊄ skeleton(H)`, or
2. some `Xi - Xj - Xk` is a non-collider path in `H` with `Xi`, `Xk`
   nonadjacent in `H`, and `Xi → Xj ← Xk` is a v-structure in `G`, or
3. some v-structure `Xi → Xj ← Xk` of `H` has `Xi ⊥̸_G Xk | Pa_H(Xk)`, where
   without loss of generality `Xi ∈ Nd_H(Xk)`.

Condition 3 quantifies over the orientation of the v-structure and requires
`Xi ∈ Nd_H(Xk)`, which makes the "without loss of generality" explicit. The
four-vertex example at the end shows that this requirement cannot be dropped.

The "if" direction uses Proposition 27 and Lemma 28 of Chickering (2002) and
the local Markov property of `H`. The "only if" direction follows Lemmas 9.1
and 9.4 of the supplement
([Section 9.1, pp. 12–17](https://arxiv.org/src/1507.02608v6/anc/supplement.pdf#page=12)): among
the failing local Markov statements of `H`, take a d-connecting path with the
fewest collider vertices and then the fewest edges, and apply Lemma 9.4 to the
`H`-path through its vertices outside `Pa_H(Xq)`.
-/

namespace OpenCausalScience.Papers.NandyEtAl2018.IndependenceMapCharacterization

open Discovery Probability.CI RaskuttiUhler2018 Moralization
open KimEtAl2026.BayesBallCorrectness
open VermaPearl1990.DAGEquivalence
open Chickering2002 OpenPaths

@[expose] public section

variable {n : Nat}

/-- Condition 1 of Theorem 4.1: `skeleton(G) ⊄ skeleton(H)`. -/
def SkeletonNotIncluded (G H : DAG n) : Prop :=
  ∃ x y, Adjacent G x y ∧ ¬ Adjacent H x y

/-- Condition 2 of Theorem 4.1: `Xi`, `Xk` are nonadjacent in `H`,
`π_H(Xi, Xj, Xk)` is a non-collider path and `π_G(Xi, Xj, Xk)` is a
v-structure. -/
def NoncolliderOverVStructure (G H : DAG n) : Prop :=
  ∃ i j k, ¬ Adjacent H i k ∧ Adjacent H i j ∧ Adjacent H j k ∧ ¬ HeadToHead H i j k ∧
    UnshieldedCollider G i j k

/-- Condition 3 of Theorem 4.1: `π_H(Xi, Xj, Xk)` is a v-structure,
`Xi ∈ Nd_H(Xk)` and `Xi ⊥̸_G Xk | Pa_H(Xk)`. -/
def DependentVStructure (G H : DAG n) : Prop :=
  ∃ i j k, UnshieldedCollider H i j k ∧ ¬ Ancestor H k i ∧
    DConnected (Conditioning.ofPredicate G (fun v => H.edge v k)) i k

private theorem walk_trans {G : DAG n} {u v w : Fin n}
    (first : G.DirectedWalk u v) (second : G.DirectedWalk v w) : G.DirectedWalk u w := by
  induction second with
  | single edge => exact .extend first edge
  | extend _ edge ih => exact .extend ih edge

private theorem ancestor_trans {G : DAG n} {u v w : Fin n}
    (first : Ancestor G u v) (second : Ancestor G v w) : Ancestor G u w := by
  rcases first with rfl | first
  · exact second
  · rcases second with rfl | second
    · exact .inr first
    · exact .inr (walk_trans first second)

private theorem ancestor_of_edge {G : DAG n} {u v w : Fin n}
    (edge : G.edge u v = true) (rest : Ancestor G v w) : Ancestor G u w :=
  ancestor_trans (.inr (.single edge)) rest

private theorem walk_of_ancestor_edge {G : DAG n} {u v w : Fin n}
    (first : Ancestor G u v) (edge : G.edge v w = true) : G.DirectedWalk u w := by
  rcases first with rfl | first
  · exact .single edge
  · exact .extend first edge

private theorem dConnected_symm {G : DAG n} {C : Fin n → Bool} {x y : Fin n}
    (connected : DConnected (Conditioning.ofPredicate G C) x y) :
    DConnected (Conditioning.ofPredicate G C) y x := by
  obtain ⟨p, m, rfl, rfl, _, linked, opened⟩ := exists_open_path connected
  have reversed := dConnected_of_open (linked_reverse linked) (open_reverse opened)
  simpa using reversed

/-- Theorem 4.1, "if": each condition rules out the independence-map relation. -/
theorem not_independenceMap_of_conditions {G H : DAG n}
    (conditions : SkeletonNotIncluded G H ∨ NoncolliderOverVStructure G H ∨
      DependentVStructure G H) :
    ¬ IndependenceMap G H := by
  intro map
  rcases conditions with ⟨x, y, edge, missing⟩ |
    ⟨i, j, k, nonadjacent, _, _, noncollider, collider⟩ |
    ⟨i, j, k, collider, nonDescendant, connected⟩
  · exact missing (map.adjacent edge)
  · rcases map.collider_or_shielded collider with preserved | shielded
    · exact noncollider preserved.2.2
    · exact nonadjacent shielded
  · have separated := parents_dSeparate (G := H) (x := k) (y := i) (Ne.symm collider.1)
      (fun edge => collider.2.1 (.inl edge)) (fun walk => nonDescendant (.inr walk))
    exact separated (dConnected_symm (map.dConnection _ i k connected))

/-! ### A failing local Markov statement -/

private theorem walk_order {H : DAG n} {order : Fin n → Nat}
    (topo : ∀ u v, H.edge u v = true → order u < order v) {u v : Fin n}
    (walk : H.DirectedWalk u v) : order u < order v := by
  induction walk with
  | single edge => exact topo _ _ edge
  | extend _ edge ih => exact Nat.lt_trans ih (topo _ _ edge)

private theorem failing_pair {G H : DAG n} (notMap : ¬ IndependenceMap G H) :
    ∃ v b, H.edge b v = false ∧ ¬ Ancestor H v b ∧
      DConnected (Conditioning.ofPredicate G (fun u => H.edge u v)) v b := by
  have unique := idxOf_injective (topological_order_perm H)
  have topo := topological_order_increases H
  apply Classical.byContradiction
  intro none
  apply notMap
  apply markov_of_ordered_local (graph_ci_graphoid G).toSemigraphoid
    (graph_oracle_matches_faithful (fun _ _ _ _ => Iff.rfl : DAGFaithful G (GraphCI G)))
    (topologicalOrder H).idxOf unique topo
  intro v
  rintro ⟨x, y, hx, hy, connected⟩
  have xv : x = v := by simpa [single] using hx
  subst xv
  have facts := hy
  simp [diff, predecessors] at facts
  obtain ⟨earlier, notParent⟩ := facts
  apply none ⟨x, y, by simpa using notParent, ?_, connected⟩
  rintro (same | walk)
  · subst same
    exact Nat.lt_irrefl _ earlier
  · exact Nat.lt_asymm earlier (walk_order topo walk)

/-! ### Lemma 9.4 along a route of positions -/

private theorem exists_greatest_le {P : Nat → Prop} {lo hi : Nat} (base : P lo)
    (le : lo ≤ hi) : ∃ u, lo ≤ u ∧ u ≤ hi ∧ P u ∧ ∀ v, u < v → v ≤ hi → ¬ P v := by
  induction hi with
  | zero =>
    refine ⟨lo, Nat.le_refl lo, le, base, fun v h1 h2 => ?_⟩
    exfalso
    omega
  | succ h ih =>
    by_cases top : P (h + 1)
    · exact ⟨h + 1, le, Nat.le_refl _, top, fun v h1 h2 => absurd h2 (by omega)⟩
    · have le' : lo ≤ h := by
        rcases Nat.lt_or_ge h lo with lt | ge
        · have same : lo = h + 1 := by omega
          subst same
          exact absurd base top
        · exact ge
      obtain ⟨u, h1, h2, pu, most⟩ := ih le'
      refine ⟨u, h1, by omega, pu, fun v hv1 hv2 => ?_⟩
      rcases Nat.lt_or_ge h v with lt | ge
      · have same : v = h + 1 := by omega
        subst same
        exact top
      · exact most v hv1 ge

/-- Positions `g 0 < ⋯ < g r` of a path whose vertices form an `H`-path from
`p 0` to `p m` through positions satisfying `N`. Every position in `N` that
was skipped between two consecutive route positions is an `H`-descendant of
both route vertices. -/
private structure Route (H : DAG n) (p : Nat → Fin n) (m : Nat) (N : Nat → Prop)
    (g : Nat → Nat) (r : Nat) : Prop where
  start : g 0 = 0
  finish : g r = m
  mono : ∀ α, α < r → g α < g (α + 1)
  inside : ∀ α, α ≤ r → N (g α)
  adjacent : ∀ α, α < r → Adjacent H (p (g α)) (p (g (α + 1)))
  skipped : ∀ α, α < r → ∀ u, g α < u → u < g (α + 1) → N u →
    Ancestor H (p (g α)) (p u) ∧ Ancestor H (p (g (α + 1))) (p u)

private theorem Route.strict {H : DAG n} {p : Nat → Fin n} {m : Nat} {N : Nat → Prop}
    {g : Nat → Nat} {r : Nat} (route : Route H p m N g r) :
    ∀ α γ, α < γ → γ ≤ r → g α < g γ := by
  intro α γ
  induction γ with
  | zero => intro h; omega
  | succ γ ih =>
    intro h hγ
    by_cases same : α = γ
    · subst same
      exact route.mono α (by omega)
    · exact Nat.lt_trans (ih (by omega) (by omega)) (route.mono γ (by omega))

private theorem merge_skipped {H : DAG n} {p : Nat → Fin n} {N : Nat → Prop} {a b c : Nat}
    (collider : HeadToHead H (p a) (p b) (p c))
    (left : ∀ u, a < u → u < b → N u → Ancestor H (p a) (p u) ∧ Ancestor H (p b) (p u))
    (right : ∀ u, b < u → u < c → N u → Ancestor H (p b) (p u) ∧ Ancestor H (p c) (p u)) :
    ∀ u, a < u → u < c → N u → Ancestor H (p a) (p u) ∧ Ancestor H (p c) (p u) := by
  intro u au uc nu
  rcases Nat.lt_trichotomy u b with lt | rfl | gt
  · obtain ⟨fromA, fromB⟩ := left u au lt nu
    exact ⟨fromA, ancestor_of_edge collider.2 fromB⟩
  · exact ⟨.inr (.single collider.1), .inr (.single collider.2)⟩
  · obtain ⟨fromB, fromC⟩ := right u gt uc nu
    exact ⟨ancestor_of_edge collider.1 fromB, fromC⟩

private def dropAt (g : Nat → Nat) (β α : Nat) : Nat := if α < β then g α else g (α + 1)

private theorem dropAt_of_lt {g : Nat → Nat} {β α : Nat} (h : α < β) : dropAt g β α = g α :=
  ite_eq_left h

private theorem dropAt_of_ge {g : Nat → Nat} {β α : Nat} (h : β ≤ α) :
    dropAt g β α = g (α + 1) :=
  ite_eq_right (by omega)

/-- Skipping a collider whose neighbours are adjacent keeps a route. -/
private theorem Route.shortcut {H : DAG n} {p : Nat → Fin n} {m : Nat} {N : Nat → Prop}
    {g : Nat → Nat} {r β : Nat} (route : Route H p m N g (r + 1)) (b0 : 0 < β)
    (br : β < r + 1) (collider : HeadToHead H (p (g (β - 1))) (p (g β)) (p (g (β + 1))))
    (shield : Adjacent H (p (g (β - 1))) (p (g (β + 1)))) :
    Route H p m N (dropAt g β) r := by
  have e : β - 1 + 1 = β := by omega
  have merged : ∀ u, g (β - 1) < u → u < g (β + 1) → N u →
      Ancestor H (p (g (β - 1))) (p u) ∧ Ancestor H (p (g (β + 1))) (p u) := by
    have left := route.skipped (β - 1) (by omega)
    rw [e] at left
    exact merge_skipped collider left (route.skipped β (by omega))
  constructor
  · rw [dropAt_of_lt b0]
    exact route.start
  · rw [dropAt_of_ge (by omega)]
    exact route.finish
  · intro α hα
    by_cases h1 : α + 1 < β
    · rw [dropAt_of_lt (by omega), dropAt_of_lt h1]
      exact route.mono α (by omega)
    · by_cases h2 : α < β
      · rw [dropAt_of_lt h2, dropAt_of_ge (by omega)]
        exact route.strict α (α + 1 + 1) (by omega) (by omega)
      · rw [dropAt_of_ge (by omega), dropAt_of_ge (by omega)]
        exact route.mono (α + 1) (by omega)
  · intro α hα
    by_cases h : α < β
    · rw [dropAt_of_lt h]
      exact route.inside α (by omega)
    · rw [dropAt_of_ge (by omega)]
      exact route.inside (α + 1) (by omega)
  · intro α hα
    by_cases h1 : α + 1 < β
    · rw [dropAt_of_lt (by omega), dropAt_of_lt h1]
      exact route.adjacent α (by omega)
    · by_cases h2 : α < β
      · rw [dropAt_of_lt h2, dropAt_of_ge (by omega)]
        have e1 : α = β - 1 := by omega
        have e2 : α + 1 + 1 = β + 1 := by omega
        rw [e2, e1]
        exact shield
      · rw [dropAt_of_ge (by omega), dropAt_of_ge (by omega)]
        exact route.adjacent (α + 1) (by omega)
  · intro α hα u lo hi nu
    by_cases h1 : α + 1 < β
    · have d1 : dropAt g β α = g α := dropAt_of_lt (by omega)
      have d2 : dropAt g β (α + 1) = g (α + 1) := dropAt_of_lt h1
      rw [d1] at lo
      rw [d2] at hi
      rw [d1, d2]
      exact route.skipped α (by omega) u lo hi nu
    · by_cases h2 : α < β
      · have e1 : α = β - 1 := by omega
        have d1 : dropAt g β α = g (β - 1) := by rw [dropAt_of_lt h2, e1]
        have d2 : dropAt g β (α + 1) = g (β + 1) := by
          rw [dropAt_of_ge (by omega), show α + 1 + 1 = β + 1 by omega]
        rw [d1] at lo
        rw [d2] at hi
        rw [d1, d2]
        exact merged u lo hi nu
      · have d1 : dropAt g β α = g (α + 1) := dropAt_of_ge (by omega)
        have d2 : dropAt g β (α + 1) = g (α + 1 + 1) := dropAt_of_ge (by omega)
        rw [d1] at lo
        rw [d2] at hi
        rw [d1, d2]
        exact route.skipped (α + 1) (by omega) u lo hi nu

/-- Lemma 9.4 for a route whose `H`-paths through route positions all
contain a collider. -/
private theorem exists_vstructure {H : DAG n} {p : Nat → Fin n} {m : Nat} {N : Nat → Prop}
    (injective : Injective p m)
    (blocked : ∀ (g : Nat → Nat) (r : Nat), g 0 = 0 → g r = m → (∀ α, α ≤ r → N (g α)) →
      (∀ α, α < r → Adjacent H (p (g α)) (p (g (α + 1)))) →
      ∃ β, 0 < β ∧ β < r ∧ HeadToHead H (p (g (β - 1))) (p (g β)) (p (g (β + 1)))) :
    ∀ r (g : Nat → Nat), Route H p m N g r →
      ∃ i j k, i < j ∧ j < k ∧ k ≤ m ∧ N i ∧ N k ∧ UnshieldedCollider H (p i) (p j) (p k) ∧
        ∀ u, i < u → u < k → N u → Ancestor H (p i) (p u) ∧ Ancestor H (p k) (p u) := by
  intro r
  induction r with
  | zero =>
    intro g route
    obtain ⟨β, b0, br, _⟩ := blocked g 0 route.start route.finish route.inside route.adjacent
    omega
  | succ r ih =>
    intro g route
    obtain ⟨β, b0, br, collider⟩ :=
      blocked g (r + 1) route.start route.finish route.inside route.adjacent
    have e : β - 1 + 1 = β := by omega
    by_cases shield : Adjacent H (p (g (β - 1))) (p (g (β + 1)))
    · exact ih _ (route.shortcut b0 br collider shield)
    · have lt1 := route.strict (β - 1) β (by omega) (by omega)
      have lt2 := route.strict β (β + 1) (by omega) (by omega)
      have km : g (β + 1) ≤ m := by
        rcases Nat.lt_or_ge (β + 1) (r + 1) with h | h
        · have := route.strict (β + 1) (r + 1) h (Nat.le_refl _)
          rw [route.finish] at this
          omega
        · have same : β + 1 = r + 1 := by omega
          rw [same, route.finish]
          exact Nat.le_refl m
      refine ⟨g (β - 1), g β, g (β + 1), lt1, lt2, km, route.inside _ (by omega),
        route.inside _ (by omega), ⟨?_, shield, collider⟩, ?_⟩
      · intro same
        have := injective _ _ (by omega) km same
        omega
      · have left := route.skipped (β - 1) (by omega)
        rw [e] at left
        exact merge_skipped collider left (route.skipped β (by omega))

private def extendAt (g : Nat → Nat) (r e α : Nat) : Nat := if α ≤ r then g α else e

private theorem extend_route {H : DAG n} {p : Nat → Fin n} {a e : Nat} {N : Nat → Prop}
    {g : Nat → Nat} {r : Nat} (route : Route H p a N g r) (ae : a < e) (ne : N e)
    (adj : Adjacent H (p a) (p e)) (between : ∀ u, a < u → u < e → ¬ N u) :
    Route H p e N (extendAt g r e) (r + 1) := by
  have below : ∀ α, α ≤ r → extendAt g r e α = g α := fun α h => ite_eq_left h
  have atR : extendAt g r e r = a := by rw [below r (Nat.le_refl r)]; exact route.finish
  have top : extendAt g r e (r + 1) = e := ite_eq_right (by omega)
  constructor
  · rw [below 0 (Nat.zero_le _)]
    exact route.start
  · exact top
  · intro α hα
    by_cases h : α < r
    · rw [below α (by omega), below (α + 1) (by omega)]
      exact route.mono α h
    · obtain rfl : α = r := by omega
      rw [atR, top]
      exact ae
  · intro α hα
    by_cases h : α ≤ r
    · rw [below α h]
      exact route.inside α h
    · obtain rfl : α = r + 1 := by omega
      rw [top]
      exact ne
  · intro α hα
    by_cases h : α < r
    · rw [below α (by omega), below (α + 1) (by omega)]
      exact route.adjacent α h
    · obtain rfl : α = r := by omega
      rw [atR, top]
      exact adj
  · intro α hα u lo hi nu
    by_cases h : α < r
    · have d1 := below α (by omega)
      have d2 := below (α + 1) (by omega)
      rw [d1] at lo
      rw [d2] at hi
      rw [d1, d2]
      exact route.skipped α h u lo hi nu
    · obtain rfl : α = r := by omega
      rw [atR] at lo
      rw [top] at hi
      exact absurd nu (between u lo hi)

/-- The positions outside `N` are isolated interior positions, so the
positions in `N` form a route. -/
private theorem initial_route {H : DAG n} {p : Nat → Fin n} {m : Nat} {N : Nat → Prop}
    (start : N 0) (adjacent : ∀ s, s < m → Adjacent H (p s) (p (s + 1)))
    (skip : ∀ s, 0 < s → s < m → ¬ N s → Adjacent H (p (s - 1)) (p (s + 1)))
    (isolated : ∀ s, 0 < s → s < m → ¬ N s → N (s - 1)) :
    ∀ e, e ≤ m → N e → ∃ r g, Route H p e N g r := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
  intro em ne
  rcases Nat.eq_zero_or_pos e with rfl | epos
  · exact ⟨0, fun _ => 0, ⟨rfl, rfl, fun α h => absurd h (Nat.not_lt_zero _), fun _ _ => start,
      fun α h => absurd h (Nat.not_lt_zero _), fun α h => absurd h (Nat.not_lt_zero _)⟩⟩
  · by_cases prev : N (e - 1)
    · obtain ⟨r, g, route⟩ := ih (e - 1) (by omega) (by omega) prev
      have adj : Adjacent H (p (e - 1)) (p e) := by
        have := adjacent (e - 1) (by omega)
        rwa [show e - 1 + 1 = e by omega] at this
      exact ⟨r + 1, extendAt g r e,
        extend_route route (by omega) ne adj (fun u lo hi => absurd hi (by omega))⟩
    · have interior : 0 < e - 1 := by
        rcases Nat.eq_zero_or_pos (e - 1) with h | h
        · rw [h] at prev
          exact absurd start prev
        · exact h
      have prev2 : N (e - 2) := by
        have := isolated (e - 1) interior (by omega) prev
        rwa [show e - 1 - 1 = e - 2 by omega] at this
      obtain ⟨r, g, route⟩ := ih (e - 2) (by omega) (by omega) prev2
      have adj : Adjacent H (p (e - 2)) (p e) := by
        have := skip (e - 1) interior (by omega) prev
        rwa [show e - 1 - 1 = e - 2 by omega, show e - 1 + 1 = e by omega] at this
      refine ⟨r + 1, extendAt g r e, extend_route route (by omega) ne adj (fun u lo hi => ?_)⟩
      have same : u = e - 1 := by omega
      rw [same]
      exact prev

/-! ### The minimal failing path -/

/-- A failing local Markov statement of `H`: `p 0 ∈ Nd_H(p m) \ Pa_H(p m)` and a
`G`-path open given `Pa_H(p m)`. -/
private structure Witness (G H : DAG n) (p : Nat → Fin n) (m : Nat) : Prop where
  injective : Injective p m
  linked : Linked G p m
  nonDescendant : ¬ Ancestor H (p m) (p 0)
  notParent : H.edge (p 0) (p m) = false
  opened : OpenGiven G (fun v => H.edge v (p m)) p m

private theorem witness_suffix {G H : DAG n} {p : Nat → Fin n} {m r : Nat}
    (witness : Witness G H p m) (rm : r < m)
    (notParent : H.edge (p r) (p m) = false) (nonDescendant : ¬ Ancestor H (p m) (p r)) :
    Witness G H (fun t => p (r + t)) (m - r) ∧
      colliderCount G (fun t => p (r + t)) (m - r) ≤ colliderCount G p m := by
  have e : r + (m - r) = m := by omega
  refine ⟨⟨injective_shift witness.injective (Nat.le_of_lt rm) (Nat.le_refl m),
    linked_shift witness.linked (Nat.le_refl m), ?_, ?_, ?_⟩, ?_⟩
  · show ¬ Ancestor H (p (r + (m - r))) (p (r + 0))
    rw [e, Nat.add_zero]
    exact nonDescendant
  · show H.edge (p (r + 0)) (p (r + (m - r))) = false
    rw [e, Nat.add_zero]
    exact notParent
  · show OpenGiven G (fun v => H.edge v (p (r + (m - r)))) (fun t => p (r + t)) (m - r)
    rw [e]
    exact open_shift (Nat.le_of_lt rm) notParent witness.opened.2.1
      (fun s h1 h2 => witness.opened.2.2 s (by omega) h2)
  · apply colliderCount_le
    intro v hv
    obtain ⟨s, s0, sm, rfl, col⟩ := colliderMask_iff.mp hv
    exact colliderMask_iff.mpr ⟨r + s, by omega, by omega, rfl, (collider_shift_iff s0).mp col⟩

/-- The path from `w = d l` back along the directed path `d` to `d jj = p u`,
followed by `p u, …, p c`. -/
private theorem junction_witness {G H : DAG n} {p d : Nat → Fin n} {m l c u jj σ a : Nat}
    {q : Fin n} (injective : Injective p m) (linked : Linked G p m) (cm : c ≤ m)
    (dstep : ∀ t, t < l → G.edge (d t) (d (t + 1)) = true)
    (jjl : jj ≤ l) (djj : d jj = p u) (σu : σ ≤ u) (uc : u ≤ c) (aσ : a < σ)
    (umost : ∀ v, u < v → v ≤ c → ¬ ∃ t, t ≤ l ∧ d t = p v)
    (dOut : ∀ t, t ≤ l → H.edge (d t) (p c) = false)
    (wq : H.edge (d l) q = true) (targetBelow : Ancestor H q (p c))
    (beyond : ∀ y, σ < y → y < c → ColliderAt G p y →
      ∃ w, H.edge w (p c) = true ∧ Ancestor G (p y) w)
    (c1 : ∀ r, a < r → r < c → ¬ ColliderAt G p r → H.edge (p r) (p c) = false) :
    Witness G H (joinPath (fun t => d (l - t)) (l - jj) (fun t => p (u + t)))
        (l - jj + (c - u)) ∧
      ∀ v, colliderMask G (joinPath (fun t => d (l - t)) (l - jj) (fun t => p (u + t)))
          (l - jj + (c - u)) v = true →
        ∃ y, u < y ∧ y < c ∧ p y = v ∧ ColliderAt G p y := by
  have dInj := directed_sequence_injective dstep
  generalize hA : (fun t => d (l - t)) = A
  generalize hB : (fun t => p (u + t)) = B
  have evalA : ∀ t, A t = d (l - t) := fun t => by rw [← hA]
  have evalB : ∀ t, B t = p (u + t) := fun t => by rw [← hB]
  generalize hla : l - jj = la
  generalize hlb : c - u = lb
  have meet : A la = B 0 := by
    rw [evalA, evalB, show l - la = jj by omega, Nat.add_zero]
    exact djj
  have valueLeft : ∀ t, t ≤ la → joinPath A la B t = d (l - t) := fun t h => by
    rw [joinPath_left h, evalA]
  have valueRight : ∀ t, la ≤ t → joinPath A la B t = p (u + (t - la)) := fun t h => by
    rw [joinPath_right meet h, evalB]
  have first : joinPath A la B 0 = d l := by
    rw [valueLeft 0 (Nat.zero_le _), Nat.sub_zero]
  have last : joinPath A la B (la + lb) = p c := by
    rw [valueRight (la + lb) (by omega), show u + (la + lb - la) = c by omega]
  have colliders : ∀ t, 0 < t → t < la + lb → ColliderAt G (joinPath A la B) t →
      la < t ∧ ColliderAt G p (u + (t - la)) := by
    intro t t0 tl col
    rcases Nat.lt_trichotomy t la with lt | same | gt
    · exfalso
      rw [collider_join_left lt] at col
      have step := dstep (l - t) (by omega)
      have e1 : A (t - 1) = d (l - t + 1) := by
        rw [evalA, show l - (t - 1) = l - t + 1 by omega]
      have into := col.1
      rw [e1, evalA, edge_asymm step] at into
      cases into
    · exfalso
      subst same
      rw [collider_join_meet meet] at col
      have step := dstep jj (by omega)
      have e1 : A (t - 1) = d (jj + 1) := by rw [evalA, show l - (t - 1) = jj + 1 by omega]
      have e2 : A t = d jj := by rw [evalA, show l - t = jj by omega]
      have into := col.1
      rw [e1, e2, edge_asymm step] at into
      cases into
    · rw [collider_join_right meet gt, ← hB] at col
      exact ⟨gt, (collider_shift_iff (by omega)).mp col⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply injective_join meet
    · intro s t hs ht same
      rw [evalA, evalA] at same
      have := dInj (l - s) (l - t) (by omega) (by omega) same
      omega
    · intro s t hs ht same
      rw [evalB, evalB] at same
      have := injective (u + s) (u + t) (by omega) (by omega) same
      omega
    · intro s t hs ht same
      rw [evalA, evalB] at same
      rcases Nat.eq_zero_or_pos t with t0 | t0
      · subst t0
        rw [Nat.add_zero, ← djj] at same
        have := dInj (l - s) jj (by omega) jjl same
        omega
      · exact absurd ⟨l - s, by omega, same⟩ (umost (u + t) (by omega) (by omega))
  · apply linked_join meet
    · intro s hs
      rw [evalA, evalA]
      have step := dstep (l - (s + 1)) (by omega)
      rw [show l - (s + 1) + 1 = l - s by omega] at step
      exact .inr step
    · intro s hs
      rw [evalB, evalB]
      have adj := linked (u + s) (by omega)
      rwa [show u + s + 1 = u + (s + 1) by omega] at adj
  · rw [last, first]
    intro anc
    exact H.no_directed_cycle q (walk_of_ancestor_edge (ancestor_trans targetBelow anc) wq)
  · rw [first, last]
    exact dOut l (Nat.le_refl l)
  · rw [last]
    refine ⟨by rw [first]; exact dOut l (Nat.le_refl l), by rw [last]; exact edge_irrefl H (p c),
      fun t t0 tl => ⟨fun col => ?_, fun noncol => ?_⟩⟩
    · obtain ⟨gt, col'⟩ := colliders t t0 tl col
      rw [valueRight t (Nat.le_of_lt gt)]
      exact beyond _ (by omega) (by omega) col'
    · by_cases side : t ≤ la
      · rw [valueLeft t side]
        exact dOut (l - t) (by omega)
      · rw [valueRight t (by omega)]
        apply c1 _ (by omega) (by omega)
        intro col'
        apply noncol
        rw [collider_join_right meet (by omega), ← hB]
        exact (collider_shift_iff (by omega)).mpr col'
  · intro v hv
    obtain ⟨t, t0, tl, rfl, col⟩ := colliderMask_iff.mp hv
    obtain ⟨gt, col'⟩ := colliders t t0 tl col
    exact ⟨u + (t - la), by omega, by omega, (valueRight t (Nat.le_of_lt gt)).symm, col'⟩

/-- Case (i) of the proof of Lemma 9.1: the subpath between the endpoints of a
v-structure of `H` is open given the parents of its target, or a collider on
it yields a failing path with fewer collider vertices. -/
private theorem case_step {G H : DAG n} {p : Nat → Fin n} {m : Nat} {q : Fin n}
    (injective : Injective p m) (linked : Linked G p m)
    (opened : OpenGiven G (fun v => H.edge v q) p m)
    (fewer : ∀ (p' : Nat → Fin n) m', Witness G H p' m' →
      colliderCount G p' m' < colliderCount G p m → DependentVStructure G H)
    {a c : Nat} (ac : a < c) (cm : c ≤ m) {j : Fin n}
    (vstructure : UnshieldedCollider H (p a) j (p c))
    (nonDescendant : ¬ Ancestor H (p c) (p a))
    (targetBelow : Ancestor H q (p c))
    (c1 : ∀ r, a < r → r < c → ¬ ColliderAt G p r → H.edge (p r) (p c) = false) :
    DependentVStructure G H := by
  by_cases c2 : ∀ s, a < s → s < c → ColliderAt G p s →
      ∃ w, H.edge w (p c) = true ∧ Ancestor G (p s) w
  · refine ⟨p a, j, p c, vstructure, nonDescendant, ?_⟩
    have connected := dConnected_of_open (C := fun v => H.edge v (p c))
      (linked_shift (a := a) linked cm)
      (open_shift (Nat.le_of_lt ac) (Bool.eq_false_iff.mpr fun e => vstructure.2.1 (.inl e))
        (edge_irrefl H (p c)) (fun s h1 h2 => ⟨c2 s h1 h2, c1 s h1 h2⟩))
    have e : a + (c - a) = c := by omega
    simpa [e] using connected
  · have bad : ∃ s, a < s ∧ s < c ∧ ColliderAt G p s ∧
        ¬ ∃ w, H.edge w (p c) = true ∧ Ancestor G (p s) w := by
      apply Classical.byContradiction
      intro none
      apply c2
      intro s h1 h2 col
      apply Classical.byContradiction
      intro lacking
      exact none ⟨s, h1, h2, col, lacking⟩
    obtain ⟨s0, s0a, s0c, s0col, s0lack⟩ := bad
    obtain ⟨σ, _, σhi, ⟨σa, σc, σcol, σlack⟩, σmost⟩ :=
      exists_greatest_le (P := fun s => a < s ∧ s < c ∧ ColliderAt G p s ∧
        ¬ ∃ w, H.edge w (p c) = true ∧ Ancestor G (p s) w)
        ⟨s0a, s0c, s0col, s0lack⟩ (show s0 ≤ c - 1 by omega)
    have beyond : ∀ y, σ < y → y < c → ColliderAt G p y →
        ∃ w, H.edge w (p c) = true ∧ Ancestor G (p y) w := by
      intro y h1 h2 col
      apply Classical.byContradiction
      intro lacking
      exact σmost y h1 (by omega) ⟨by omega, h2, col, lacking⟩
    obtain ⟨w, wq, wBelow⟩ := (opened.2.2 σ (by omega) (by omega)).1 σcol
    obtain ⟨d, l, d0, dl, dstep⟩ := exists_directed_sequence wBelow
    have dBelow : ∀ t, t ≤ l → Ancestor G (p σ) (d t) := by
      intro t ht
      rw [← d0]
      exact directed_sequence_ancestor dstep t ht
    have dOut : ∀ t, t ≤ l → H.edge (d t) (p c) = false := fun t ht =>
      Bool.eq_false_iff.mpr fun e => σlack ⟨d t, e, dBelow t ht⟩
    obtain ⟨u, σu, uc, ⟨jj, jjl, djj⟩, umost⟩ :=
      exists_greatest_le (P := fun u => ∃ t, t ≤ l ∧ d t = p u) ⟨0, Nat.zero_le _, d0⟩
        (Nat.le_of_lt σc)
    obtain ⟨witness, colliders⟩ := junction_witness injective linked cm dstep jjl djj σu uc σa
      umost dOut (by rw [dl]; exact wq) targetBelow beyond c1
    apply fewer _ _ witness
    apply colliderCount_lt (v := p σ)
    · intro v hv
      obtain ⟨y, uy, yc, rfl, col⟩ := colliders v hv
      exact colliderMask_iff.mpr ⟨y, by omega, by omega, rfl, col⟩
    · exact colliderMask_iff.mpr ⟨σ, by omega, by omega, rfl, σcol⟩
    · apply Bool.eq_false_iff.mpr
      intro hv
      obtain ⟨y, uy, yc, same, _⟩ := colliders _ hv
      have := injective y σ (by omega) (by omega) same
      omega

/-- One step of the proof of Lemma 9.1 for a failing path, given the result
for failing paths with fewer collider vertices, or with as many collider
vertices and fewer edges. -/
private theorem witness_step {G H : DAG n}
    (a1 : ∀ x y, Adjacent G x y → Adjacent H x y)
    (a2 : ∀ i j k, UnshieldedCollider G i j k → ¬ HeadToHead H i j k → Adjacent H i k)
    {p : Nat → Fin n} {m : Nat} (witness : Witness G H p m)
    (fewer : ∀ (p' : Nat → Fin n) m', Witness G H p' m' →
      colliderCount G p' m' < colliderCount G p m → DependentVStructure G H)
    (shorter : ∀ (p' : Nat → Fin n) m', Witness G H p' m' →
      colliderCount G p' m' ≤ colliderCount G p m → m' < m → DependentVStructure G H) :
    DependentVStructure G H := by
  have opened := witness.opened
  by_cases bad : ∃ r, 0 < r ∧ r < m ∧ H.edge (p r) (p m) = false ∧ ¬ Ancestor H (p m) (p r)
  · obtain ⟨r, _, rm, notParent, nonDescendant⟩ := bad
    obtain ⟨suffix, le⟩ := witness_suffix witness rm notParent nonDescendant
    exact shorter _ _ suffix le (by omega)
  -- (p5)
  have below : ∀ r, 0 < r → r < m → H.edge (p r) (p m) = false → Ancestor H (p m) (p r) :=
    fun r r0 rm notParent =>
      Classical.byContradiction fun nonDescendant => bad ⟨r, r0, rm, notParent, nonDescendant⟩
  -- (p4)
  have colliderOfParent : ∀ s, 0 < s → s < m → H.edge (p s) (p m) = true →
      ColliderAt G p s := by
    intro s s0 sm parent
    apply Classical.byContradiction
    intro noncollider
    have outside : H.edge (p s) (p m) = false := (opened.2.2 s s0 sm).2 noncollider
    rw [parent] at outside
    cases outside
  have isolatedPair : ∀ s, 0 < s → s + 1 < m → H.edge (p s) (p m) = true →
      H.edge (p (s + 1)) (p m) = true → False := by
    intro s s0 sm parent parent'
    have col := colliderOfParent s s0 (by omega) parent
    have col' := colliderOfParent (s + 1) (by omega) sm parent'
    have forward : G.edge (p s) (p (s + 1)) = true := by simpa using col'.1
    have back := col.2
    rw [edge_asymm forward] at back
    cases back
  -- (p6)
  have skip : ∀ s, 0 < s → s < m → H.edge (p s) (p m) = true →
      Adjacent H (p (s - 1)) (p (s + 1)) := by
    intro s s0 sm parent
    have col := colliderOfParent s s0 sm parent
    by_cases gAdj : Adjacent G (p (s - 1)) (p (s + 1))
    · exact a1 _ _ gAdj
    · refine a2 (p (s - 1)) (p s) (p (s + 1)) ⟨?_, gAdj, col⟩ ?_
      · intro same
        have := witness.injective (s - 1) (s + 1) (by omega) (by omega) same
        omega
      · rintro ⟨_, back⟩
        have nextBelow : Ancestor H (p m) (p (s + 1)) := by
          by_cases last : s + 1 = m
          · rw [last]
            exact .inl rfl
          · apply below (s + 1) (by omega) (by omega)
            cases hparent : H.edge (p (s + 1)) (p m) with
            | false => rfl
            | true => exact absurd (isolatedPair s s0 (by omega) parent hparent) id
        exact H.no_directed_cycle (p m) (.extend (walk_of_ancestor_edge nextBelow back) parent)
  -- (p2): `p 0 ⊥_H p m | Pa_H(p m)`
  have hSeparated :
      ¬ DConnected (Conditioning.ofPredicate H (fun v => H.edge v (p m))) (p 0) (p m) := by
    intro connected
    have distinct : p m ≠ p 0 := fun same => witness.nonDescendant (.inl same)
    exact parents_dSeparate (G := H) (x := p m) (y := p 0) distinct
      (fun e => by rw [witness.notParent] at e; cases e)
      (fun walk => witness.nonDescendant (.inr walk)) (dConnected_symm connected)
  have blocked : ∀ (g : Nat → Nat) (r : Nat), g 0 = 0 → g r = m →
      (∀ α, α ≤ r → H.edge (p (g α)) (p m) = false) →
      (∀ α, α < r → Adjacent H (p (g α)) (p (g (α + 1)))) →
      ∃ β, 0 < β ∧ β < r ∧ HeadToHead H (p (g (β - 1))) (p (g β)) (p (g (β + 1))) := by
    intro g r g0 gr inside adjacent
    apply Classical.byContradiction
    intro none
    apply hSeparated
    have connected := dConnected_of_open (G := H) (C := fun v => H.edge v (p m))
      (p := fun α => p (g α)) (m := r) adjacent
      ⟨inside 0 (Nat.zero_le _), inside r (Nat.le_refl r),
        fun β b0 br => ⟨fun col => absurd ⟨β, b0, br, col⟩ none, fun _ => inside β (by omega)⟩⟩
    simpa [g0, gr] using connected
  have isolated : ∀ s, 0 < s → s < m → ¬ H.edge (p s) (p m) = false →
      H.edge (p (s - 1)) (p m) = false := by
    intro s s0 sm notN
    have parent : H.edge (p s) (p m) = true := by simpa using notN
    cases hprev : H.edge (p (s - 1)) (p m) with
    | false => rfl
    | true =>
      exfalso
      rcases Nat.eq_zero_or_pos (s - 1) with h | h
      · rw [h, witness.notParent] at hprev
        cases hprev
      · have e : s - 1 + 1 = s := by omega
        exact isolatedPair (s - 1) h (by omega) hprev (by rw [e]; exact parent)
  obtain ⟨r, g, route⟩ := initial_route (H := H) (p := p) (m := m)
    (N := fun s => H.edge (p s) (p m) = false) witness.notParent
    (fun s hs => a1 _ _ (witness.linked s hs))
    (fun s s0 sm notN => skip s s0 sm (by simpa using notN)) isolated m (Nat.le_refl m)
    (edge_irrefl H (p m))
  obtain ⟨i, j, k, ij, jk, km, ni, nk, vstructure, between⟩ :=
    exists_vstructure (N := fun s => H.edge (p s) (p m) = false) witness.injective blocked r g
      route
  have kBelow : Ancestor H (p m) (p k) := by
    by_cases last : k = m
    · rw [last]
      exact .inl rfl
    · exact below k (by omega) (by omega) nk
  have notParentOf : ∀ t, 0 < t → t < m → ¬ ColliderAt G p t → H.edge (p t) (p m) = false := by
    intro t t0 tm noncollider
    cases h : H.edge (p t) (p m) with
    | false => rfl
    | true => exact absurd (colliderOfParent t t0 tm h) noncollider
  by_cases orient : Ancestor H (p k) (p i)
  · -- case (ii): reverse the path and exchange the endpoints of the v-structure
    have i0 : 0 < i := by
      rcases Nat.eq_zero_or_pos i with h | h
      · exfalso
        rw [h] at orient
        exact witness.nonDescendant (ancestor_trans kBelow orient)
      · exact h
    have iBelow : Ancestor H (p m) (p i) := below i i0 (by omega) ni
    have notBack : ¬ Ancestor H (p i) (p k) := by
      intro back
      rcases orient with same | walk
      · have := witness.injective k i (by omega) (by omega) same
        omega
      · rcases back with same' | walk'
        · have := witness.injective i k (by omega) (by omega) same'
          omega
        · exact H.no_directed_cycle _ (walk_trans walk walk')
    have e1 : m - (m - i) = i := by omega
    have e2 : m - (m - k) = k := by omega
    apply case_step (p := fun t => p (m - t)) (m := m) (q := p m)
      (injective_reverse witness.injective) (linked_reverse witness.linked)
      (open_reverse opened) (by rw [colliderCount_reverse]; exact fewer)
      (a := m - k) (c := m - i) (by omega) (by omega) (j := p j)
    · show UnshieldedCollider H (p (m - (m - k))) (p j) (p (m - (m - i)))
      rw [e1, e2]
      exact ⟨Ne.symm vstructure.1, fun adj => vstructure.2.1 (Or.symm adj),
        vstructure.2.2.2, vstructure.2.2.1⟩
    · show ¬ Ancestor H (p (m - (m - i))) (p (m - (m - k)))
      rw [e1, e2]
      exact notBack
    · show Ancestor H (p m) (p (m - (m - i)))
      rw [e1]
      exact iBelow
    · intro t lo hi noncollider
      show H.edge (p (m - t)) (p (m - (m - i))) = false
      rw [e1]
      have noncollider' : ¬ ColliderAt G p (m - t) := fun col =>
        noncollider ((collider_reverse_iff (by omega) (by omega)).mpr col)
      have anc := (between (m - t) (by omega) (by omega)
        (notParentOf (m - t) (by omega) (by omega) noncollider')).1
      apply Bool.eq_false_iff.mpr
      intro edge
      rcases anc with same | walk
      · have := witness.injective i (m - t) (by omega) (by omega) same
        omega
      · exact H.no_directed_cycle _ (.extend walk edge)
  · -- case (i)
    apply case_step (p := p) (q := p m) witness.injective witness.linked opened fewer
      (a := i) (c := k) (by omega) km (j := p j) vstructure orient kBelow
    intro t lo hi noncollider
    have anc := (between t lo hi (notParentOf t (by omega) (by omega) noncollider)).2
    apply Bool.eq_false_iff.mpr
    intro edge
    rcases anc with same | walk
    · have := witness.injective k t (by omega) (by omega) same
      omega
    · exact H.no_directed_cycle _ (.extend walk edge)

private theorem dependent_of_witness {G H : DAG n}
    (a1 : ∀ x y, Adjacent G x y → Adjacent H x y)
    (a2 : ∀ i j k, UnshieldedCollider G i j k → ¬ HeadToHead H i j k → Adjacent H i k) :
    ∀ c m (p : Nat → Fin n), colliderCount G p m = c → Witness G H p m →
      DependentVStructure G H := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ihc =>
  intro m
  induction m using Nat.strongRecOn with
  | ind m ihm =>
  intro p count witness
  subst count
  refine witness_step a1 a2 witness (fun p' m' w' lt => ihc _ lt m' p' rfl w')
    (fun p' m' w' le lt => ?_)
  rcases Nat.lt_or_ge (colliderCount G p' m') (colliderCount G p m) with h | h
  · exact ihc _ h m' p' rfl w'
  · exact ihm m' lt p' (by omega) w'

/-- Theorem 4.1, "only if" (Lemma 9.1 of the supplement together with the
first two conditions). -/
theorem conditions_of_not_independenceMap {G H : DAG n} (notMap : ¬ IndependenceMap G H) :
    SkeletonNotIncluded G H ∨ NoncolliderOverVStructure G H ∨ DependentVStructure G H := by
  by_cases c1 : SkeletonNotIncluded G H
  · exact .inl c1
  by_cases c2 : NoncolliderOverVStructure G H
  · exact .inr (.inl c2)
  refine .inr (.inr ?_)
  have a1 : ∀ x y, Adjacent G x y → Adjacent H x y := fun x y edge =>
    Classical.byContradiction fun missing => c1 ⟨x, y, edge, missing⟩
  have a2 : ∀ i j k, UnshieldedCollider G i j k → ¬ HeadToHead H i j k → Adjacent H i k :=
    fun i j k collider noncollider => Classical.byContradiction fun missing =>
      c2 ⟨i, j, k, missing, a1 _ _ (.inl collider.2.2.1), a1 _ _ (.inr collider.2.2.2),
        noncollider, collider⟩
  obtain ⟨v, b, notParent, nonDescendant, connected⟩ := failing_pair notMap
  obtain ⟨p, m, rfl, rfl, injective, linked, opened⟩ :=
    exists_open_path (dConnected_symm connected)
  exact dependent_of_witness a1 a2 _ m p rfl
    ⟨injective, linked, nonDescendant, notParent, opened⟩

/-- Theorem 4.1: `H` is not an independence map of `G` iff one of the three
conditions holds. -/
theorem not_independenceMap_iff {G H : DAG n} :
    ¬ IndependenceMap G H ↔
      SkeletonNotIncluded G H ∨ NoncolliderOverVStructure G H ∨ DependentVStructure G H :=
  ⟨conditions_of_not_independenceMap, not_independenceMap_of_conditions⟩

/-! ### The non-descendant requirement in condition 3 -/

/-- The DAG `X3 → X4 → X1 → X2 ← X3`, with `X1, X2, X3, X4` as `0, 1, 2, 3`. -/
def descendantEndpoint : DAG 4 where
  edge u v := (u.val == 2 && v.val == 3) || (u.val == 3 && v.val == 0) ||
    (u.val == 0 && v.val == 1) || (u.val == 2 && v.val == 1)
  rank v := [2, 3, 0, 1].getD v.val 0
  edge_increases := by decide

private def descendantPath (t : Nat) : Fin 4 := if t = 0 then 0 else if t = 1 then 3 else 2

/-- Condition 3 needs `Xi ∈ Nd_H(Xk)`. In `descendantEndpoint`, the
v-structure `X1 → X2 ← X3` has `X1 ⊥̸ X3 | Pa(X3)` through `X1 ← X4 ← X3`,
and `X1` is a descendant of `X3`, although the DAG is an independence map of
itself. -/
theorem vstructure_dependence_without_nondescendant :
    UnshieldedCollider descendantEndpoint 0 1 2 ∧ Ancestor descendantEndpoint 2 0 ∧
      DConnected (Conditioning.ofPredicate descendantEndpoint
        (fun v => descendantEndpoint.edge v 2)) 0 2 ∧
      IndependenceMap descendantEndpoint descendantEndpoint := by
  have linked : Linked descendantEndpoint descendantPath 2 := by
    intro s hs
    match s, hs with
    | 0, _ => exact .inr (by decide)
    | 1, _ => exact .inr (by decide)
  have opened : OpenGiven descendantEndpoint (fun v => descendantEndpoint.edge v 2)
      descendantPath 2 := by
    refine ⟨by decide, by decide, fun s s0 s2 => ?_⟩
    obtain rfl : s = 1 := by omega
    exact ⟨fun col => absurd col.1 (by decide), fun _ => by decide⟩
  refine ⟨⟨by decide, fun adjacent => ?_, by decide, by decide⟩,
    .inr (.extend (.single (v := 3) (by decide)) (by decide)),
    dConnected_of_open linked opened, IndependenceMap.refl _⟩
  rcases adjacent with edge | edge
  · exact absurd edge (by decide)
  · exact absurd edge (by decide)

/-- Condition 3, with the non-descendant requirement, fails for
`descendantEndpoint` and itself, as Theorem 4.1 requires. -/
theorem not_dependentVStructure_descendantEndpoint :
    ¬ DependentVStructure descendantEndpoint descendantEndpoint := fun dependent =>
  not_independenceMap_of_conditions (.inr (.inr dependent)) (IndependenceMap.refl _)

end

end OpenCausalScience.Papers.NandyEtAl2018.IndependenceMapCharacterization
