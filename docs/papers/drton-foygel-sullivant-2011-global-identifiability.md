# Drton, Foygel and Sullivant (2011), global identifiability of linear SEMs

<!-- topic: Linear graphical models -->

[Paper index](../paper-checks.md)

Theorem 2 characterizes when the parametrization $\varphi_G$ of the
linear Gaussian structural equation model of an acyclic mixed graph
fails to be injective. This happens exactly when some induced subgraph
$G_A$ has a directed part that contains a converging arborescence and a
connected bidirected part. A converging arborescence has at least two
nodes, and its edges form a spanning tree with a directed path from
every other node to the root. Corollary 1 specializes the theorem to
graphs with at most four nodes.
[arXiv:1003.1146v3, Theorem 2 and Corollary 1, p. 5](https://arxiv.org/pdf/1003.1146v3#page=5)
(reprint of Annals of Statistics 39(2), 865–886, DOI 10.1214/10-AOS859;
the page numbers below are those of the reprint)

The companion proves the graphical side of Theorem 2 and checks the
paper's graphs. The parametrization $\varphi_G$, its injectivity and the
rationality of its inverse are not formalized. The link between the
graphical condition and injectivity is the paper's theorem, not a Lean
result.

## The arborescence condition and reachable closures

[ConvergingArborescence.lean](../../OpenCausalScience/Papers/DrtonEtAl2011/ConvergingArborescence.lean)
uses `MixedGraph`, in which a directed and a bidirected edge may join
the same pair, so the bows of the paper's multigraph setting are
representable. Acyclicity is a rank that increases along directed
edges. `ConvergingArborescence graph A root` asks for the root and a
second vertex in `A` and for a parent map with decreasing height that
sends each other vertex of `A` along a directed edge to a vertex of `A`.
The parent edges form a spanning tree of `A` converging to the root.
`ArborescenceObstruction` adds that the bidirected part on `A` is
connected (`DistrictConnected`).

- `convergingArborescence_iff`: in an acyclic graph, the arborescence
  condition holds exactly when `A` contains the root and at least one
  other vertex, and every vertex of `A` has a directed path inside `A` to
  the root.
- `subset_reachableClosure_of_obstruction`: every such `A` lies in the
  reachable closure $\langle \mathrm{root} \rangle$ of
  [Shpitser, Evans and Richardson](shpitser-evans-richardson-2018-maximal-arid.md).
  This direction needs no acyclicity.
- `obstruction_of_reachableClosure`: in an acyclic graph, a closure
  $\langle v \rangle$ with a second vertex is itself such an `A`, with root
  $v$. Every vertex of the closure has a directed path inside it to $v$,
  and the closure is bidirected-connected.
- `obstruction_iff_not_arid`: an acyclic mixed graph has an induced
  subgraph as in Theorem 2 exactly when it is not arid, that is, when
  $\langle v \rangle \neq \{v\}$ for some $v$. This is the graphical
  equivalence behind the restatement of Theorem 2 as Theorem 6 of
  Shpitser, Evans and Richardson. `not_arid_of_obstruction` gives the
  forward direction without acyclicity.
- `bow_obstruction` and `arid_has_no_bow`: a bow $i \to j$, $i \leftrightarrow j$
  is such a subgraph on $\{i, j\}$, so an arid graph has no bow.

The text says that the directed part of $G_A$ "contains" a converging
arborescence. The Lean definition requires the arborescence to span `A`,
as in the proofs of Sections 4 and 5. An arborescence on a proper subset
would contradict Corollary 1. In the simple graph
$1 \to 2$, $1 \leftrightarrow 3$, $2 \leftrightarrow 3$, the directed part
has an arborescence on $\{1, 2\}$ and the bidirected part is connected.
`pathWithSiblings_simple_arid` and `pathWithSiblings_no_obstruction`
show that this graph is arid and has no spanning obstruction.

## Figures and examples

[Figures.lean](../../OpenCausalScience/Papers/DrtonEtAl2011/Figures.lean)
evaluates reachable closures in the kernel. Vertex $i$ of a figure is
`i - 1` in Lean.

- Figure 1 (p. 3) is simple and not arid. The closure of vertex 5 is the
  whole graph, and `figure1_obstruction` exhibits it as the induced
  subgraph of Theorem 2.
  [Figure 1 and Example 1, p. 3](https://arxiv.org/pdf/1003.1146v3#page=3)
- Both graphs of Figure 3 are simple and not arid. In each, the closure
  of the sink is the whole graph (`figure3_closures`).
- In Figure 4, only vertex 4 has a closure larger than itself. It is
  $\{1, 2, 3, 4\}$, which `figure4_obstruction` exhibits as the induced
  subgraph. [Example 2 and Figure 4, pp. 10–11](https://arxiv.org/pdf/1003.1146v3#page=10)
- The instrumental variable graph $1 \to 2 \to 3$, $2 \leftrightarrow 3$
  of §2 is not arid (`instrument_not_arid`). The paper cites it as
  generically but not globally identifiable.
  [§2, p. 7](https://arxiv.org/pdf/1003.1146v3#page=7)
- The chain $1 \to 2 \to 3$ with $1 \leftrightarrow 3$ is simple and arid,
  although vertex 1 is both a sibling and an ancestor of vertex 3.

The parameter values of Examples 1 and 2 and their fibers are not
checked.

## Corollary 1 in graph form

The first sentence of Corollary 1 says that an acyclic mixed graph with
at most three nodes has an injective parametrization exactly when it is
simple. Through Theorem 2 this becomes a statement about graphs, which
Lean proves for every acyclic `MixedGraph` with at most three vertices.

- `simple_of_arid`: every arid mixed graph is simple. It holds for any
  number of vertices and needs no acyclicity.
- `arid_iff_simple_of_le_three`: an acyclic mixed graph with at most
  three vertices is arid exactly when it is simple. A graph on two or
  three vertices has the directed and bidirected edges of one of 8 or
  512 enumerated graphs (`twoVertexGraphOf_edges`,
  `threeVertexGraphOf_edges`). Aridity and simplicity depend only on
  these edges (`arid_congr_graph`, `simple_congr_graph`). The kernel
  checks every enumerated graph without a directed cycle.
- `obstruction_iff_not_simple_of_le_three`: in the same graphs, an
  induced subgraph as in Theorem 2 exists exactly when the graph is not
  simple.

The second sentence says that exactly two unlabeled simple acyclic
mixed graphs on four nodes have a non-injective parametrization.
`four_vertex_not_arid` checks the 729 simple graphs on four vertices
whose directed edges increase the label. Each of them that is not arid
is isomorphic to a graph of Figure 3. `figure3_not_isomorphic` shows
that the two graphs of Figure 3 are not isomorphic. Two facts needed to
reach all acyclic graphs on four vertices are not formalized: every
such graph can be relabelled so that its directed edges increase the
label, and relabelling preserves aridity.

## What remains open

The analytic results are not formalized. These include the
parametrization $\varphi_G$, Theorem 1, the stepwise inversion of
Section 3, Lemmas 1–9, Propositions 1–4 and the rational inverse in
Theorem 2. Corollaries 2 and 3 are also not formalized. The four-vertex part of Corollary 1 additionally depends on
the relabelling facts listed above.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | Ann. Statist. 39 (2011), arXiv 1003.1146v3 | Source comparison of Theorem 2 and Corollary 1 | `gpt-6.3-astra` | `persistent` | The noninjectivity criterion uses an induced subgraph with both directed and bidirected conditions and assumes acyclicity. |
