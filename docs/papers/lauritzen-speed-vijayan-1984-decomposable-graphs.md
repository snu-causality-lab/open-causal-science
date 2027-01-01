# Lauritzen, Speed and Vijayan (1984), decomposable graphs and hypergraphs

<!-- topic: Graphical Markov models -->

For a connected graph, Theorem 2 equates decomposability of the
clique hypergraph with triangulation. A perfect ordering of the cliques
gives the running intersection property used to combine marginals.
[Journal of the Australian Mathematical Society 36, p. 26, Theorem 2](https://doi.org/10.1017/S1446788700027300)

[EliminationBags.lean](../../OpenCausalScience/Papers/LauritzenSpeedVijayan1984/EliminationBags.lean)
starts with a supplied perfect elimination order. The later
neighbours of a vertex form a clique. The bag of the vertex is that
clique together with the vertex. A vertex with later neighbours attaches
its bag to the bag of the earliest such neighbour. That parent bag contains
all the later neighbours. A vertex with none starts a root of the forest.

`running_intersection` constructs a parent path from every bag
containing a vertex to that vertex's own bag, staying in the bags
that contain it. This proves running intersection for elimination
bags, which can include nonmaximal cliques. Constructing a perfect
elimination order from an arbitrary chordal graph, restricting the
forest to maximal cliques, and the reverse implication of Theorem 2
are separate. [Probability messages](lauritzen-spiegelhalter-1988-local-computations.md)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | J. Aust. Math. Soc. A 36 (1984) | Source comparison of Theorem 2, p. 26 and the elimination bags | `gpt-6.3-astra` | `persistent` | **Corrected.** Restored the connected-graph hypothesis. The Lean construction takes an elimination order and allows a forest of bags. |
