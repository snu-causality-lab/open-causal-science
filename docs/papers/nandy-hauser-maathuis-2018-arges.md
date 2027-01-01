# Nandy, Hauser and Maathuis (2018), independence maps for ARGES

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)

Nandy, Hauser and Maathuis study the consistency of greedy equivalence search (GES) and of its adaptively restricted hybrid versions (ARGES). The consistency argument for ARGES rests on Theorem 4.1, a graphical characterization of when a DAG $H$ fails to be an independence map of a DAG $G$. By Definition 2.2, $H$ is an independence map of $G$ when $\mathrm{CI}(H) \subseteq \mathrm{CI}(G)$. The checked source is arXiv:1507.02608v6 (3 February 2018), published in Ann. Statist. 46(6A), 2018. Statement and page numbers refer to the arXiv version. The main text proves the "if" direction. For the "only if" direction it refers to Section 9.1 of the supplementary material, distributed with v6 as an arXiv ancillary file, where Lemmas 9.1–9.4 give the proof. [Definition 2.2, p. 7](https://arxiv.org/pdf/1507.02608v6#page=7) · [Theorem 4.1, p. 10](https://arxiv.org/pdf/1507.02608v6#page=10) · [Supplement, Section 9.1, pp. 12–17](https://arxiv.org/src/1507.02608v6/anc/supplement.pdf#page=12)

## Theorem 4.1

[IndependenceMapCharacterization.lean](../../OpenCausalScience/Papers/NandyEtAl2018/IndependenceMapCharacterization.lean) proves `not_independenceMap_iff` for arbitrary finite DAGs `G` and `H` on the same vertices. The relation is the existing `Chickering2002.IndependenceMap G H`, defined as `IsMarkov H (graphOracle G)`. It states that every d-separation of two vertices in `H` also holds in `G`, which is $\mathrm{CI}(H) \subseteq \mathrm{CI}(G)$ for the graphical independence models. The three conditions are formalized as follows.

| Declaration | Condition |
| --- | --- |
| `SkeletonNotIncluded G H` | Condition 1: some pair adjacent in `G` is nonadjacent in `H`. |
| `NoncolliderOverVStructure G H` | Condition 2: for some `i, j, k`, the vertices `i` and `k` are nonadjacent in `H`, both are adjacent to `j` in `H` without `i → j ← k`, and `i → j ← k` is a v-structure of `G`. |
| `DependentVStructure G H` | Condition 3: for some `i, j, k`, `i → j ← k` is a v-structure of `H`, $i \notin \mathrm{De}_H(k)$, and `i` and `k` are d-connected in `G` given $\mathrm{Pa}_H(k)$. |

`not_independenceMap_of_conditions` proves the "if" direction and `conditions_of_not_independenceMap` the "only if" direction.

Condition 3 ends with "where without loss of generality we assume $X_i \in \mathrm{Nd}_H(X_k)$". The conditioning set $\mathrm{Pa}_H(X_k)$ depends on which endpoint is called $X_k$, so the two orientations of a v-structure give different statements. `DependentVStructure` therefore quantifies over ordered triples and requires `¬ Ancestor H k i`. This requirement is necessary. In the DAG $X_3 \to X_4 \to X_1 \to X_2 \leftarrow X_3$, the v-structure $X_1 \to X_2 \leftarrow X_3$ has $X_1$ d-connected to $X_3$ given $\mathrm{Pa}(X_3) = \emptyset$ through $X_1 \leftarrow X_4 \leftarrow X_3$, and $X_1$ is a descendant of $X_3$. The DAG is an independence map of itself. `vstructure_dependence_without_nondescendant` checks these facts, and `not_dependentVStructure_descendantEndpoint` confirms that the formalized condition 3 fails for this DAG.

## Proofs

For the "if" direction, conditions 1 and 2 use Proposition 27 and Lemma 28 of Chickering (2002), available as `IndependenceMap.adjacent` and `IndependenceMap.collider_or_shielded` in [InclusionStructure.lean](../../OpenCausalScience/Papers/Chickering2002/InclusionStructure.lean). For condition 3, `parents_dSeparate` in [DAGEquivalence.lean](../../OpenCausalScience/Papers/VermaPearl1990/DAGEquivalence.lean) gives $X_i \perp_H X_k \mid \mathrm{Pa}_H(X_k)$, which an independence map carries to `G`. [Chickering (2002) record](chickering-2002-greedy-equivalence-search.md)

The "only if" direction follows the supplement's proof of Lemma 9.1. If `H` is not an independence map of `G`, the ordered local Markov property of `H` for a topological order fails in `G`, by the contrapositive of `markov_of_ordered_local` in [DeletionIndependence.lean](../../OpenCausalScience/Papers/Chickering2002/DeletionIndependence.lean). This gives a vertex $X_q$ and a non-descendant non-parent $X_1$ of $X_q$ in `H` that is d-connected to $X_q$ in `G` given $\mathrm{Pa}_H(X_q)$. The proof chooses such a pair and open path with the fewest collider vertices and, among those, the fewest edges, by nested strong induction. It proves properties (p1)–(p6) for that path and applies Lemma 9.4 to the `H`-path through the path vertices outside $\mathrm{Pa}_H(X_q)$. Cases (i) and (ii) then either show that the subpath between the endpoints of the v-structure is open given the parents of its target, or lead from the last collider with no descendant among those parents, along a directed path, to an open path with fewer colliders. Case (ii) is case (i) on the reversed path. Lemma 9.4 is proved in a stronger form for a sequence of path positions. It also records that every skipped vertex outside $\mathrm{Pa}_H(X_q)$ is a descendant of both endpoints of the v-structure, which is property (1) of the supplement.

[OpenPaths.lean](../../OpenCausalScience/Papers/NandyEtAl2018/OpenPaths.lean) supplies the path operations. A path is a function from positions $0, \dots, m$ to vertices. `exists_open_path` extracts an open path without repeated vertices from the d-connection of the [Bayes-ball module](../../OpenCausalScience/Papers/KimEtAl2026/BayesBallCorrectness.lean), and `dConnected_of_open` gives the converse. Reversal (`open_reverse`), subpaths (`open_shift`) and concatenation (`joinPath`, `linked_join`, `injective_join` and the collider lemmas) preserve openness under the stated conditions. `colliderCount` counts the collider vertices of a path, and `colliderCount_lt` gives the strict decrease used in the induction.

## A step in the proof of (p6)

Property (p6) states that if an interior vertex $X_s$ of the chosen path is a parent of $X_q$ in `H`, then $X_{s-1}$ and $X_{s+1}$ are adjacent in `H`. The supplement applies (p5) to both neighbors, although (p5) concerns interior vertices and $X_1$ is a non-descendant of $X_q$ by (p2). The Lean proof needs only the next vertex $X_{s+1}$. It is either $X_q$ itself, included under the paper's reflexive descendant convention, or an interior non-parent of $X_q$ covered by (p5). In both cases it is a descendant of $X_s$, so the triple is a non-collider in `H`. [Descendant convention, p. 5](https://arxiv.org/pdf/1507.02608v6#page=5) · [Supplement, p. 15](https://arxiv.org/src/1507.02608v6/anc/supplement.pdf#page=15)

## What remains open

The statistical results remain open, including Corollary 4.1, ARGES consistency in Theorems 4.2 and 4.3, the high-dimensional results of Section 5, Theorem 6.1 and the nonparanormal extension in Section 7.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | arXiv 1507.02608v6 and supplement | Source comparison of Theorem 4.1 and supplement p. 15, (p5)–(p6) | `gpt-6.3-astra` | `persistent` | The supplement applies (p5) to both neighbors although its index range excludes the first endpoint. The companion uses the next neighbor. |
