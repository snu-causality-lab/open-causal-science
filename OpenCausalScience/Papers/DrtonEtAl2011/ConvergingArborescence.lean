module
public import OpenCausalScience.Papers.RichardsonEtAl2023.ReachableClosure

/-! # Converging arborescences and reachable closures

Drton, Foygel and Sullivant, *Global identifiability of linear structural
equation models*, Ann. Statist. 39(2) (2011), 865–886, arXiv:1003.1146v3,
Theorem 2 (p. 5). For an acyclic mixed graph the covariance parametrization
fails to be injective exactly when some induced subgraph has a directed part
containing a converging arborescence and a connected bidirected part. The
paper requires an arborescence to have at least two nodes and to span its
node set.

The analytic content of Theorem 2 (injectivity, rational inverse) is not
formalized here. This module proves the graph statement that links it to
Shpitser, Evans and Richardson (2018), Theorem 6 and Definition 7: such an
induced subgraph with sink `v` exists exactly when the reachable closure of
`v` is larger than `{v}`, and in that case the closure is one of them. The
backward direction uses acyclicity; the forward direction does not.

Sources: https://arxiv.org/pdf/1003.1146v3#page=5 and
https://www.auai.org/uai2018/proceedings/papers/255.pdf#page=5
-/

namespace OpenCausalScience.Papers.DrtonEtAl2011.ConvergingArborescence

open TianPearl2003.IdentifyRecurrence TianPearl2003.IdentifyReachability
open Shpitser2023.FixedPointObstruction RichardsonEtAl2023.ReachableClosure

@[expose] public section

variable {n : Nat}

/-- DFS (2011), p. 5: the directed part of the subgraph induced by `A` contains a
spanning arborescence converging to `root`, on at least two nodes. Every other
vertex of `A` has a chosen outgoing edge inside `A`, and `height` decreases
along chosen edges, so the chosen edges form a spanning tree in which every
vertex has a directed path to `root`. -/
def ConvergingArborescence (graph : MixedGraph n) (A : Vertices n) (root : Fin n) : Prop :=
  root ∈ A ∧ (∃ v ∈ A, v ≠ root) ∧
    ∃ next : Fin n → Fin n, ∃ height : Fin n → Nat, ∀ v ∈ A, v ≠ root →
      next v ∈ A ∧ graph.edge v false (next v) true = true ∧ height (next v) < height v

/-- The induced subgraph of DFS (2011), Theorem 2: its directed part contains an
arborescence converging to `root` and its bidirected part is connected. -/
def ArborescenceObstruction (graph : MixedGraph n) (A : Vertices n) (root : Fin n) : Prop :=
  ConvergingArborescence graph A root ∧ DistrictConnected graph A

theorem reaches_root {graph : MixedGraph n} {A : Vertices n} {root : Fin n}
    (tree : ConvergingArborescence graph A root) :
    ∀ v ∈ A, descendant graph A v root := by
  obtain ⟨rootIn, _, next, height, chosen⟩ := tree
  have climb : ∀ k, ∀ v ∈ A, height v ≤ k → descendant graph A v root := by
    intro k
    induction k with
    | zero =>
      intro v member low
      by_cases same : v = root
      · subst same
        exact .seed member (beq_iff_eq.mpr rfl)
      · have lower := (chosen v member same).2.2
        exact absurd low (by omega)
    | succ k ih =>
      intro v member low
      by_cases same : v = root
      · subst same
        exact .seed member (beq_iff_eq.mpr rfl)
      · obtain ⟨nextIn, arrow, lower⟩ := chosen v member same
        exact prepend_arrow member arrow (ih _ nextIn (by omega))
  exact fun v member => climb _ v member (Nat.le_refl _)

/-- In an acyclic graph, directed paths inside `A` from every vertex to `root`
yield a converging arborescence. -/
theorem convergingArborescence_of_reaches {graph : MixedGraph n} {A : Vertices n}
    {root : Fin n} (rank : Fin n → Nat)
    (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b)
    (rootIn : root ∈ A) (proper : ∃ v ∈ A, v ≠ root)
    (reaches : ∀ v ∈ A, descendant graph A v root) : ConvergingArborescence graph A root := by
  classical
  obtain ⟨bound, below⟩ := exists_rank_bound rank
  let good (v c : Fin n) : Prop :=
    c ∈ A ∧ graph.edge v false c true = true ∧ descendant graph A c root
  let next (v : Fin n) : Fin n := if h : ∃ c, good v c then Classical.choose h else v
  refine ⟨rootIn, proper, next, fun v => bound - rank v, fun v member distinct => ?_⟩
  have existsGood : ∃ c, good v c := by
    rcases first_step (reaches v member) with same | ⟨c, cIn, arrow, rest⟩
    · exact absurd same.symm distinct
    · exact ⟨c, cIn, arrow, rest⟩
  have chosen : good v (next v) := by
    have unfold : next v = Classical.choose existsGood := dite_eq_left existsGood
    rw [unfold]
    exact Classical.choose_spec existsGood
  obtain ⟨nextIn, arrow, _⟩ := chosen
  have up := ranked v (next v) arrow
  have := below (next v)
  exact ⟨nextIn, arrow, show bound - rank (next v) < bound - rank v by omega⟩

theorem convergingArborescence_iff {graph : MixedGraph n} {A : Vertices n} {root : Fin n}
    (rank : Fin n → Nat) (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b) :
    ConvergingArborescence graph A root ↔
      root ∈ A ∧ (∃ v ∈ A, v ≠ root) ∧ ∀ v ∈ A, descendant graph A v root :=
  ⟨fun tree => ⟨tree.1, tree.2.1, reaches_root tree⟩,
   fun ⟨rootIn, proper, reaches⟩ =>
    convergingArborescence_of_reaches rank ranked rootIn proper reaches⟩

theorem mem_ancestors_of_descendant {graph : MixedGraph n} {A target : Vertices n}
    {v t : Fin n} (path : descendant graph A v t) (ancestor : t ∈ ancestors graph A target) :
    v ∈ ancestors graph A target := by
  induction path with
  | seed _ selected => exact (beq_iff_eq.mp selected) ▸ ancestor
  | step before _ arrow ih =>
    exact ih (ancestors_closed_under_parents graph A target arrow before.in_current ancestor)

/-- Every induced subgraph of Theorem 2 with sink `root` lies inside the reachable
closure of `root`. No fixing order keeping `root` can fix one of its vertices. -/
theorem subset_reachableClosure_of_obstruction {graph : MixedGraph n} {current A : Vertices n}
    {root : Fin n} (inside : A ⊆ current) (obstruction : ArborescenceObstruction graph A root) :
    A ⊆ reachableClosure graph current [root] := by
  obtain ⟨tree, connected⟩ := obstruction
  have rootAncestor : root ∈ ancestors graph A [root] :=
    (mem_ancestors_iff graph A [root] root).mpr (.seed tree.1 (by simp))
  exact fixed_point_survives_fixing (target := [root])
    (fun v h => by rw [List.mem_singleton.mp h]; exact tree.1) connected
    (fun x member => mem_ancestors_of_descendant (reaches_root tree x member) rootAncestor)
    (reachableClosure_order graph current [root]) inside

/-- SER (2018), §4.2: in an acyclic graph the closure of `v`, when larger than
`{v}`, is a `v`-rooted C-tree in the sense of Theorem 2. -/
theorem obstruction_of_reachableClosure {graph : MixedGraph n} (rank : Fin n → Nat)
    (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b) {current : Vertices n}
    {v : Fin n} (present : v ∈ current)
    (proper : ∃ w ∈ reachableClosure graph current [v], w ≠ v) :
    ArborescenceObstruction graph (reachableClosure graph current [v]) v := by
  have vIn : v ∈ reachableClosure graph current [v] :=
    mem_reachableClosure_of_mem present (List.mem_singleton_self v)
  have fixables : ∀ u, Fixable graph (reachableClosure graph current [v]) u → u ∈ [v] :=
    fun _ fixable => mem_target_of_fixable fixable
  refine ⟨convergingArborescence_of_reaches rank ranked vIn proper (fun u member => ?_),
    singleton_closure_districtConnected rank ranked present⟩
  obtain ⟨t, tIn, path⟩ := reaches_target_in_closure rank ranked fixables member
  rw [List.mem_singleton.mp tIn] at path
  exact path

/-- The graph part of DFS (2011), Theorem 2 with a fixed sink, restated as in SER
(2018), Theorem 6: an induced subgraph with an arborescence converging to `v`
and a connected bidirected part exists exactly when `⟨v⟩ ≠ {v}`. -/
theorem rooted_obstruction_iff {graph : MixedGraph n} (rank : Fin n → Nat)
    (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b) (v : Fin n) :
    (∃ A, ArborescenceObstruction graph A v) ↔
      ∃ w ∈ reachableClosure graph (List.finRange n) [v], w ≠ v := by
  constructor
  · rintro ⟨A, obstruction⟩
    obtain ⟨w, member, distinct⟩ := obstruction.1.2.1
    exact ⟨w, subset_reachableClosure_of_obstruction (fun x _ => List.mem_finRange x)
      obstruction member, distinct⟩
  · intro proper
    exact ⟨_, obstruction_of_reachableClosure rank ranked (List.mem_finRange v) proper⟩

theorem not_arid_of_obstruction {graph : MixedGraph n} {A : Vertices n} {v : Fin n}
    (obstruction : ArborescenceObstruction graph A v) : ¬ Arid graph := by
  rw [not_arid_iff]
  obtain ⟨w, member, distinct⟩ := obstruction.1.2.1
  exact ⟨v, w, subset_reachableClosure_of_obstruction (fun x _ => List.mem_finRange x)
    obstruction member, distinct⟩

/-- DFS (2011), Theorem 2, graph condition: an acyclic mixed graph has an induced
subgraph whose directed part contains a converging arborescence and whose
bidirected part is connected exactly when it is not arid (SER 2018, Theorem 6
and Definition 7). -/
theorem obstruction_iff_not_arid {graph : MixedGraph n} (rank : Fin n → Nat)
    (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b) :
    (∃ A v, ArborescenceObstruction graph A v) ↔ ¬ Arid graph := by
  constructor
  · rintro ⟨A, v, obstruction⟩
    exact not_arid_of_obstruction obstruction
  · intro notArid
    obtain ⟨v, proper⟩ := (not_arid_iff graph).mp notArid
    obtain ⟨A, obstruction⟩ := (rooted_obstruction_iff rank ranked v).mpr proper
    exact ⟨A, v, obstruction⟩

/-- DFS (2011), p. 5: the edges `i → j` and `i ↔ j` form an arborescence and a
connected bidirected part on `{i, j}`. -/
theorem bow_obstruction {graph : MixedGraph n} {i j : Fin n}
    (directed : graph.edge i false j true = true) (bidirected : graph.edge i true j true = true) :
    ArborescenceObstruction graph [i, j] j := by
  have distinct : i ≠ j := by
    intro same
    subst same
    rw [graph.loop_free] at directed
    contradiction
  refine ⟨⟨by simp, ⟨i, by simp, distinct⟩, fun _ => j, fun v => if v = j then 0 else 1, ?_⟩, ?_⟩
  · intro v member other
    have isI : v = i := by
      rcases List.mem_cons.mp member with same | rest
      · exact same
      · exact absurd (List.mem_singleton.mp rest) other
    subst isI
    exact ⟨by simp, directed, by simp [distinct]⟩
  · have back : graph.edge j true i true = true := (graph.symmetric j true i true).trans bidirected
    intro u uIn w wIn
    rw [mem_district_iff]
    have uCases : u = i ∨ u = j := by simpa using uIn
    have wCases : w = i ∨ w = j := by simpa using wIn
    rcases uCases with rfl | rfl <;> rcases wCases with rfl | rfl
    · exact .seed uIn (beq_iff_eq.mpr rfl)
    · exact .step (.seed uIn (beq_iff_eq.mpr rfl)) wIn bidirected
    · exact .step (.seed uIn (beq_iff_eq.mpr rfl)) wIn back
    · exact .seed uIn (beq_iff_eq.mpr rfl)

/-- DFS (2011), p. 5: only simple graphs can satisfy the condition of Theorem 2.
An arid graph has no pair joined by both a directed and a bidirected edge. -/
theorem arid_has_no_bow {graph : MixedGraph n} (arid : Arid graph) (i j : Fin n) :
    ¬ (graph.edge i false j true = true ∧ graph.edge i true j true = true) :=
  fun ⟨directed, bidirected⟩ => not_arid_of_obstruction (bow_obstruction directed bidirected) arid

end
end OpenCausalScience.Papers.DrtonEtAl2011.ConvergingArborescence
