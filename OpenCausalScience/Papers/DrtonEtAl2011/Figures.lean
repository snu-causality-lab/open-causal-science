module
public import OpenCausalScience.Papers.DrtonEtAl2011.ConvergingArborescence
public import OpenCausalScience.Graph.DirectedMixedGraph

/-! # Figures 1, 3 and 4 and Corollary 1

Drton, Foygel and Sullivant (2011), arXiv:1003.1146v3: Figure 1 (p. 3),
Corollary 1 and Figure 3 (p. 5), the instrumental variable graph of §2
(p. 7), and Example 2 with Figure 4 (pp. 10–11). Vertex `i` of a figure is
`i - 1` here. The reachable closures are evaluated by the kernel. Through
`obstruction_iff_not_arid`, a graph that is not arid has an induced subgraph
of Theorem 2. The parameter values of Examples 1 and 2 and the analytic
injectivity statements are not checked.

Corollary 1 is proved in graph form. An arid graph is simple, for any number of
vertices. On at most three vertices an acyclic mixed graph is arid exactly when
it is simple; every such graph has the directed and bidirected edges of one of
512 enumerated graphs, which the kernel checks. On four vertices, the kernel
checks the 729 simple graphs whose directed edges increase the label: each one
that is not arid is isomorphic to a graph of Figure 3, and these two graphs are
not isomorphic. That every acyclic graph on four vertices can be relabelled in
this way, and that relabelling preserves aridity, is not formalized.

Source: https://arxiv.org/pdf/1003.1146v3#page=5
-/

namespace OpenCausalScience.Papers.DrtonEtAl2011.Figures

open TianPearl2003.IdentifyRecurrence
open RichardsonEtAl2023.ReachableClosure ConvergingArborescence

@[expose] public section

/-- DFS (2011), p. 5: at most one edge joins two vertices of an acyclic mixed
graph, that is, no directed edge has a parallel bidirected edge. -/
def Simple {n : Nat} (graph : MixedGraph n) : Prop :=
  ∀ i j : Fin n, ¬ (graph.edge i false j true = true ∧ graph.edge i true j true = true)

instance {n : Nat} (graph : MixedGraph n) : Decidable (Simple graph) := by
  unfold Simple
  infer_instance

/-! ## Figure 1 -/

/-- Figure 1: `1 → 2 → 3 → 4 → 5`, `2 ↔ 4`, `3 ↔ 5`, `1 ↔ 4` and `1 ↔ 5`. -/
def figure1 : MixedGraph 5 :=
  MixedGraph.ofArcs [(0, 1), (1, 2), (2, 3), (3, 4)] [(1, 3), (2, 4), (0, 3), (0, 4)]

theorem figure1_ranked : ∀ a b, figure1.edge a false b true = true → a.val < b.val := by
  decide +kernel

/-- The closure of vertex 5 is the whole graph. -/
theorem figure1_closure : reachableClosure figure1 (List.finRange 5) [4] = [0, 1, 2, 3, 4] := by
  decide +kernel

theorem figure1_simple_not_arid : Simple figure1 ∧ ¬ Arid figure1 := by
  decide +kernel

theorem figure1_obstruction : ArborescenceObstruction figure1 [0, 1, 2, 3, 4] 4 := by
  rw [← figure1_closure]
  exact obstruction_of_reachableClosure (fun v => v.val) figure1_ranked (List.mem_finRange 4)
    ⟨0, by rw [figure1_closure]; decide, by decide⟩

/-! ## Figure 3 -/

/-- Figure 3, left. With the left, middle, top and right vertices as 0–3:
`0 → 2 → 3`, `1 → 3`, `0 ↔ 1`, `1 ↔ 2` and `0 ↔ 3`. -/
def figure3Left : MixedGraph 4 :=
  MixedGraph.ofArcs [(0, 2), (2, 3), (1, 3)] [(0, 1), (1, 2), (0, 3)]

/-- Figure 3, right. With the left, middle, top and right vertices as 0–3:
`0 → 1 → 2 → 3`, `0 ↔ 2`, `1 ↔ 3` and `0 ↔ 3`. -/
def figure3Right : MixedGraph 4 :=
  MixedGraph.ofArcs [(0, 1), (1, 2), (2, 3)] [(0, 2), (1, 3), (0, 3)]

theorem figure3_ranked :
    (∀ a b, figure3Left.edge a false b true = true → a.val < b.val) ∧
      ∀ a b, figure3Right.edge a false b true = true → a.val < b.val := by
  decide +kernel

/-- In both graphs the closure of the sink is the whole graph. -/
theorem figure3_closures :
    reachableClosure figure3Left (List.finRange 4) [3] = [0, 1, 2, 3] ∧
      reachableClosure figure3Right (List.finRange 4) [3] = [0, 1, 2, 3] := by
  decide +kernel

/-- Corollary 1: both graphs of Figure 3 are simple and not arid. -/
theorem figure3_simple_not_arid :
    Simple figure3Left ∧ ¬ Arid figure3Left ∧ Simple figure3Right ∧ ¬ Arid figure3Right := by
  decide +kernel

/-! ## Figure 4 and Example 2 -/

/-- Figure 4: `1 → 2 → 3 → 4`, `1 ↔ 3`, `2 ↔ 4`, `1 ↔ 4` and `1 ↔ 5`. -/
def figure4 : MixedGraph 5 :=
  MixedGraph.ofArcs [(0, 1), (1, 2), (2, 3)] [(0, 2), (1, 3), (0, 3), (0, 4)]

theorem figure4_ranked : ∀ a b, figure4.edge a false b true = true → a.val < b.val := by
  decide +kernel

/-- Only vertex 4 has a closure larger than itself; it consists of vertices 1–4. -/
theorem figure4_closures :
    reachableClosure figure4 (List.finRange 5) [3] = [0, 1, 2, 3] ∧
      ∀ v : Fin 5, v ≠ 3 → reachableClosure figure4 (List.finRange 5) [v] = [v] := by
  decide +kernel

theorem figure4_simple_not_arid : Simple figure4 ∧ ¬ Arid figure4 := by
  decide +kernel

/-- Example 2: Figure 4 has the induced subgraph of Theorem 2 on vertices 1–4. -/
theorem figure4_obstruction : ArborescenceObstruction figure4 [0, 1, 2, 3] 3 := by
  rw [← figure4_closures.1]
  exact obstruction_of_reachableClosure (fun v => v.val) figure4_ranked (List.mem_finRange 3)
    ⟨0, by rw [figure4_closures.1]; decide, by decide⟩

/-! ## Corollary 1: bows and small graphs -/

/-- DFS (2011), p. 5: a bow `1 → 2`, `1 ↔ 2`. -/
def bow : MixedGraph 2 := MixedGraph.ofArcs [(0, 1)] [(0, 1)]

theorem bow_closure : reachableClosure bow (List.finRange 2) [1] = [0, 1] := by
  decide +kernel

theorem bow_not_arid : ¬ Arid bow :=
  not_arid_of_obstruction (bow_obstruction (graph := bow) (i := 0) (j := 1) rfl rfl)

/-- DFS (2011), §2: the instrumental variable graph `1 → 2 → 3`, `2 ↔ 3`. -/
def instrument : MixedGraph 3 := MixedGraph.ofArcs [(0, 1), (1, 2)] [(1, 2)]

theorem instrument_not_arid : ¬ Arid instrument := by
  decide +kernel

/-- `1 → 2 → 3` with `1 ↔ 3`: simple and arid, although vertex 1 is both a
sibling and an ancestor of vertex 3. -/
def chainWithSibling : MixedGraph 3 := MixedGraph.ofArcs [(0, 1), (1, 2)] [(0, 2)]

theorem chainWithSibling_simple_arid : Simple chainWithSibling ∧ Arid chainWithSibling := by
  decide +kernel

/-- `1 → 2`, `1 ↔ 3` and `2 ↔ 3`. The directed part has an arborescence on
`{1, 2}` and the bidirected part is connected, yet no induced subgraph has a
spanning converging arborescence with a connected bidirected part. Theorem 2 is
therefore read with the arborescence spanning `A`, as Corollary 1 requires. -/
def pathWithSiblings : MixedGraph 3 := MixedGraph.ofArcs [(0, 1)] [(0, 2), (1, 2)]

theorem pathWithSiblings_simple_arid : Simple pathWithSiblings ∧ Arid pathWithSiblings := by
  decide +kernel

theorem pathWithSiblings_no_obstruction :
    ¬ ∃ A v, ArborescenceObstruction pathWithSiblings A v :=
  fun ⟨_, _, obstruction⟩ => not_arid_of_obstruction obstruction pathWithSiblings_simple_arid.2

/-- Every arid mixed graph is simple: a bow is an induced subgraph of Theorem 2. -/
theorem simple_of_arid {n : Nat} {graph : MixedGraph n} (arid : Arid graph) : Simple graph :=
  arid_has_no_bow arid

theorem simple_congr_graph {n : Nat} {first second : MixedGraph n}
    (directed : ∀ a b, first.edge a false b true = second.edge a false b true)
    (bidirected : ∀ a b, first.edge a true b true = second.edge a true b true) :
    Simple first ↔ Simple second := by
  unfold Simple
  simp only [directed, bidirected]

/-- No directed cycle of length two or three. -/
def NoShortCycle {n : Nat} (graph : MixedGraph n) : Prop :=
  ∀ a b c : Fin n, ¬ (graph.edge a false b true = true ∧ graph.edge b false a true = true) ∧
    ¬ (graph.edge a false b true = true ∧ graph.edge b false c true = true ∧
      graph.edge c false a true = true)

instance {n : Nat} (graph : MixedGraph n) : Decidable (NoShortCycle graph) := by
  unfold NoShortCycle
  infer_instance

theorem noShortCycle_of_ranked {n : Nat} {graph : MixedGraph n} (rank : Fin n → Nat)
    (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b) :
    NoShortCycle graph := by
  intro a b c
  refine ⟨fun ⟨ab, ba⟩ => ?_, fun ⟨ab, bc, ca⟩ => ?_⟩
  · have := ranked a b ab
    have := ranked b a ba
    omega
  · have := ranked a b ab
    have := ranked b c bc
    have := ranked c a ca
    omega

private theorem fin2_forall {P : Fin 2 → Prop} (zero : P 0) (one : P 1) : ∀ a, P a
  | ⟨0, _⟩ => zero
  | ⟨1, _⟩ => one
  | ⟨_ + 2, bound⟩ => absurd bound (by omega)

private theorem fin3_forall {P : Fin 3 → Prop} (zero : P 0) (one : P 1) (two : P 2) : ∀ a, P a
  | ⟨0, _⟩ => zero
  | ⟨1, _⟩ => one
  | ⟨2, _⟩ => two
  | ⟨_ + 3, bound⟩ => absurd bound (by omega)

/-- The mixed graph on two vertices with the selected edges `1 → 2`, `2 → 1`
and `1 ↔ 2`. -/
def twoVertexGraph (d01 d10 b01 : Bool) : MixedGraph 2 :=
  MixedGraph.ofArcs ((if d01 then [(0, 1)] else []) ++ (if d10 then [(1, 0)] else []))
    (if b01 then [(0, 1)] else [])

theorem twoVertexGraph_arid_iff_simple :
    ∀ d01 d10 b01 : Bool, NoShortCycle (twoVertexGraph d01 d10 b01) →
      (Arid (twoVertexGraph d01 d10 b01) ↔ Simple (twoVertexGraph d01 d10 b01)) := by
  decide +kernel

/-- The two-vertex graph with the directed and bidirected edges of `graph`. -/
def twoVertexGraphOf (graph : MixedGraph 2) : MixedGraph 2 :=
  twoVertexGraph (graph.edge 0 false 1 true) (graph.edge 1 false 0 true) (graph.edge 0 true 1 true)

theorem twoVertexGraphOf_edges (graph : MixedGraph 2) :
    (∀ a b, (twoVertexGraphOf graph).edge a false b true = graph.edge a false b true) ∧
      ∀ a b, (twoVertexGraphOf graph).edge a true b true = graph.edge a true b true := by
  refine ⟨fin2_forall (fin2_forall ?_ ?_) (fin2_forall ?_ ?_),
    fin2_forall (fin2_forall ?_ ?_) (fin2_forall ?_ ?_)⟩
  all_goals
    try rw [graph.symmetric 1 true 0 true]
    first
    | rw [MixedGraph.loop_free, MixedGraph.loop_free]
    | unfold twoVertexGraphOf
      generalize graph.edge 0 false 1 true = d01, graph.edge 1 false 0 true = d10,
        graph.edge 0 true 1 true = b01
      revert d01 d10 b01
      decide +kernel

/-- The mixed graph on three vertices with the selected directed edges `i → j`
and bidirected edges `i ↔ j`. -/
def threeVertexGraph (d01 d10 d02 d20 d12 d21 b01 b02 b12 : Bool) : MixedGraph 3 :=
  MixedGraph.ofArcs
    (([((0 : Fin 3), (1 : Fin 3)), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)].zip
      [d01, d10, d02, d20, d12, d21]).filterMap fun entry => if entry.2 then some entry.1 else none)
    (([((0 : Fin 3), (1 : Fin 3)), (0, 2), (1, 2)].zip [b01, b02, b12]).filterMap
      fun entry => if entry.2 then some entry.1 else none)

theorem threeVertexGraph_arid_iff_simple :
    ∀ d01 d10 d02 d20 d12 d21 b01 b02 b12 : Bool,
      NoShortCycle (threeVertexGraph d01 d10 d02 d20 d12 d21 b01 b02 b12) →
        (Arid (threeVertexGraph d01 d10 d02 d20 d12 d21 b01 b02 b12) ↔
          Simple (threeVertexGraph d01 d10 d02 d20 d12 d21 b01 b02 b12)) := by
  decide +kernel

/-- The three-vertex graph with the directed and bidirected edges of `graph`. -/
def threeVertexGraphOf (graph : MixedGraph 3) : MixedGraph 3 :=
  threeVertexGraph (graph.edge 0 false 1 true) (graph.edge 1 false 0 true)
    (graph.edge 0 false 2 true) (graph.edge 2 false 0 true) (graph.edge 1 false 2 true)
    (graph.edge 2 false 1 true) (graph.edge 0 true 1 true) (graph.edge 0 true 2 true)
    (graph.edge 1 true 2 true)

theorem threeVertexGraphOf_edges (graph : MixedGraph 3) :
    (∀ a b, (threeVertexGraphOf graph).edge a false b true = graph.edge a false b true) ∧
      ∀ a b, (threeVertexGraphOf graph).edge a true b true = graph.edge a true b true := by
  refine ⟨fin3_forall (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_),
    fin3_forall (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_)⟩
  all_goals
    try rw [graph.symmetric 1 true 0 true]
    try rw [graph.symmetric 2 true 0 true]
    try rw [graph.symmetric 2 true 1 true]
    first
    | rw [MixedGraph.loop_free, MixedGraph.loop_free]
    | unfold threeVertexGraphOf
      generalize graph.edge 0 false 1 true = d01, graph.edge 1 false 0 true = d10,
        graph.edge 0 false 2 true = d02, graph.edge 2 false 0 true = d20,
        graph.edge 1 false 2 true = d12, graph.edge 2 false 1 true = d21,
        graph.edge 0 true 1 true = b01, graph.edge 0 true 2 true = b02,
        graph.edge 1 true 2 true = b12
      revert d01 d10 d02 d20 d12 d21 b01 b02 b12
      decide +kernel

/-- Every mixed graph on one vertex is simple and arid. -/
theorem one_vertex_simple_arid (graph : MixedGraph 1) : Simple graph ∧ Arid graph := by
  refine ⟨fun i j edges => ?_, fun v w => ?_⟩
  · have same : i = j := Subsingleton.elim i j
    subst same
    rw [graph.loop_free] at edges
    exact Bool.noConfusion edges.1
  · have same : w = v := Subsingleton.elim w v
    subst same
    exact ⟨fun _ => rfl, fun _ =>
      mem_reachableClosure_of_mem (List.mem_finRange w) (List.mem_singleton_self w)⟩

theorem two_vertex_arid_iff_simple (graph : MixedGraph 2) (rank : Fin 2 → Nat)
    (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b) :
    Arid graph ↔ Simple graph := by
  obtain ⟨directed, bidirected⟩ := twoVertexGraphOf_edges graph
  rw [← arid_congr_graph directed bidirected, ← simple_congr_graph directed bidirected]
  exact twoVertexGraph_arid_iff_simple _ _ _ (noShortCycle_of_ranked rank
    fun a b arrow => ranked a b (by rw [← directed]; exact arrow))

theorem three_vertex_arid_iff_simple (graph : MixedGraph 3) (rank : Fin 3 → Nat)
    (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b) :
    Arid graph ↔ Simple graph := by
  obtain ⟨directed, bidirected⟩ := threeVertexGraphOf_edges graph
  rw [← arid_congr_graph directed bidirected, ← simple_congr_graph directed bidirected]
  exact threeVertexGraph_arid_iff_simple _ _ _ _ _ _ _ _ _ (noShortCycle_of_ranked rank
    fun a b arrow => ranked a b (by rw [← directed]; exact arrow))

/-- DFS (2011), Corollary 1, first sentence, in graph form: an acyclic mixed
graph with at most three vertices is arid exactly when it is simple. -/
theorem arid_iff_simple_of_le_three {n : Nat} (small : n ≤ 3) (graph : MixedGraph n)
    (rank : Fin n → Nat) (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b) :
    Arid graph ↔ Simple graph := by
  rcases n with _ | _ | _ | _ | n
  · exact ⟨fun _ i => i.elim0, fun _ v => v.elim0⟩
  · exact iff_of_true (one_vertex_simple_arid graph).2 (one_vertex_simple_arid graph).1
  · exact two_vertex_arid_iff_simple graph rank ranked
  · exact three_vertex_arid_iff_simple graph rank ranked
  · omega

/-- Corollary 1 with Theorem 2 in graph form: for an acyclic mixed graph with at
most three vertices, an induced subgraph as in Theorem 2 exists exactly when the
graph is not simple. -/
theorem obstruction_iff_not_simple_of_le_three {n : Nat} (small : n ≤ 3) (graph : MixedGraph n)
    (rank : Fin n → Nat) (ranked : ∀ a b, graph.edge a false b true = true → rank a < rank b) :
    (∃ A v, ArborescenceObstruction graph A v) ↔ ¬ Simple graph := by
  rw [obstruction_iff_not_arid rank ranked, arid_iff_simple_of_le_three small graph rank ranked]

/-! ## Corollary 1: four vertices -/

/-- `map` is injective and carries the directed and bidirected edges of `first`
exactly onto those of `second`. -/
def EdgeIsomorphism {n : Nat} (map : Fin n → Fin n) (first second : MixedGraph n) : Prop :=
  (∀ i j, map i = map j → i = j) ∧ ∀ u v,
    first.edge u false v true = second.edge (map u) false (map v) true ∧
      first.edge u true v true = second.edge (map u) true (map v) true

instance {n : Nat} (map : Fin n → Fin n) (first second : MixedGraph n) :
    Decidable (EdgeIsomorphism map first second) := by
  unfold EdgeIsomorphism
  infer_instance

def Isomorphic {n : Nat} (first second : MixedGraph n) : Prop :=
  ∃ map : Fin n → Fin n, EdgeIsomorphism map first second

/-- The map whose values are the base-4 digits of `code`. -/
def mapOfCode (code : Fin 256) (i : Fin 4) : Fin 4 :=
  ⟨code.val / 4 ^ i.val % 4, Nat.mod_lt _ (by decide)⟩

/-- The pairs `i < j` of four vertices, in the order of the base-3 digits of
`fourVertexGraph`. -/
def fourVertexPairs : List (Fin 4 × Fin 4) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The 729 simple mixed graphs on four vertices whose directed edges increase
the label: digit `k` of `code` in base 3 puts no edge, `i → j` or `i ↔ j` on pair
`k` of `fourVertexPairs`. -/
def fourVertexGraph (code : Fin 729) : MixedGraph 4 :=
  let entries := fourVertexPairs.zip ((List.range 6).map fun k => code.val / 3 ^ k % 3)
  MixedGraph.ofArcs (entries.filterMap fun entry => if entry.2 = 1 then some entry.1 else none)
    (entries.filterMap fun entry => if entry.2 = 2 then some entry.1 else none)

theorem fourVertexGraph_simple_ranked :
    ∀ code : Fin 729, Simple (fourVertexGraph code) ∧
      ∀ a b, (fourVertexGraph code).edge a false b true = true → a.val < b.val := by
  decide +kernel

private theorem four_vertex_search :
    ∀ code : Fin 729, Arid (fourVertexGraph code) ∨
      (∃ map : Fin 256, EdgeIsomorphism (mapOfCode map) (fourVertexGraph code) figure3Left) ∨
      ∃ map : Fin 256, EdgeIsomorphism (mapOfCode map) (fourVertexGraph code) figure3Right := by
  decide +kernel

/-- Corollary 1, second sentence, in graph form for the simple four-vertex graphs
whose directed edges increase the label: each one that is not arid is
isomorphic to a graph of Figure 3. -/
theorem four_vertex_not_arid (code : Fin 729) (notArid : ¬ Arid (fourVertexGraph code)) :
    Isomorphic (fourVertexGraph code) figure3Left ∨
      Isomorphic (fourVertexGraph code) figure3Right := by
  rcases four_vertex_search code with arid | ⟨map, iso⟩ | ⟨map, iso⟩
  · exact absurd arid notArid
  · exact .inl ⟨_, iso⟩
  · exact .inr ⟨_, iso⟩

/-- The two graphs of Figure 3 are not isomorphic: vertex 4 of the left graph has
two parents, while no vertex of the right graph has two. -/
theorem figure3_not_isomorphic : ¬ Isomorphic figure3Left figure3Right := by
  rintro ⟨map, injective, edges⟩
  have oneParent : ∀ x y z : Fin 4, figure3Right.edge x false z true = true →
      figure3Right.edge y false z true = true → x = y := by
    decide +kernel
  have first : figure3Right.edge (map 1) false (map 3) true = true := by
    rw [← (edges 1 3).1]
    decide
  have second : figure3Right.edge (map 2) false (map 3) true = true := by
    rw [← (edges 2 3).1]
    decide
  exact absurd (injective 1 2 (oneParent _ _ _ first second)) (by decide)

end
end OpenCausalScience.Papers.DrtonEtAl2011.Figures
