# Zhao, Zheng and Liu (2005), minimal collider paths in MAGs

<!-- topic: Graph equivalence -->

[Paper index](../paper-checks.md)

[On the Markov equivalence of maximal ancestral graphs](https://doi.org/10.1360/04ys0023), Theorem 2.1, characterizes equivalent MAGs by the same skeleton and the same minimal collider paths. The [companion](../../OpenCausalScience/Papers/ZhaoEtAl2005/MinimalColliderPaths.lean) reuses maximality and equality of legal singleton separation queries. A minimal path with any interior vertex has nonadjacent endpoints. An unshielded collider chain transfers to the other graph. The last collider status of a path discriminating in both graphs also transfers by applying the same separating set.

The subsequence argument is general. If every minimal collider path is a collider path in the other graph in both directions, then it remains minimal. Any shorter candidate in the second graph would have a minimal collider subsequence that transfers back and contradicts minimality in the first graph.

If the internal collider turns of a source discriminating prefix already agree in the second graph, the parent orientations transfer in order by the shared separator test. The remaining part of necessity is the construction and ordering of those prefixes for every shielded triple of an arbitrary minimal collider path. The converse characterization and the construction of an equivalent DAG are separate proof obligations. The [local background knowledge companion](wang-qin-zhou-2023-local-background-knowledge.md) still takes its initial PAG display condition as a premise.
