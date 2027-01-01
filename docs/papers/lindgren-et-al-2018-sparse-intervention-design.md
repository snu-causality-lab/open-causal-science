# Lindgren et al. (2018), sparse intervention design

<!-- topic: Experimental design -->

[Paper index](../paper-checks.md)

> **Verified counterexample** · [Theorem 11](#counterexample-to-the-printed-factor) · With 37 vertices and target size three, Algorithm 2 uses two targets while the optimum is one and the printed factor is $73/37$.

Lindgren, Kocaoglu, Dimakis and Vishwanath, *Experimental Design for Cost-Aware Learning of Causal Graphs*, NeurIPS 2018. Section 6 gives Algorithm 2 and Theorem 11. Appendix C in the proceedings supplement supplies the proof. [Proceedings](https://proceedings.neurips.cc/paper/2018/hash/ba3e9b6a519cfddc560b5d53210df1bd-Abstract.html) · [Paper, pp. 7–8](https://proceedings.neurips.cc/paper_files/paper/2018/file/ba3e9b6a519cfddc560b5d53210df1bd-Paper.pdf#page=7) · [Proceedings supplement, Appendix C](https://proceedings.neurips.cc/paper_files/paper/2018/file/ba3e9b6a519cfddc560b5d53210df1bd-Supplemental.zip)

## Counterexample to the printed factor

Algorithm 2 colors the subgraph induced by a minimum vertex cover and splits
each color class into targets of size at most $k$. Theorem 11 bounds the
number of targets by $(1+k(\Delta+1)\Delta/n)\mathrm{OPT}$, with $n$ the
number of vertices and $\Delta$ the maximum degree.

Take an edge $a-b$, attach two leaves to each endpoint, and add 31 isolates.
The graph has a perfect elimination order with at most one later neighbour
per vertex, $n=37$, $n_+=6$ nonisolated vertices, and $\Delta=k=3$.
A cover of size at most two must contain both centers, since omitting
either forces its three neighbours into the cover. The adjacent centers
require two colors, so Algorithm 2 returns $\{a\}$ and $\{b\}$. One
intervention on $a$ and both leaves of $b$ cuts all five edges. The graph
has an edge, so the optimum is one. The printed upper bound gives
$2\le 73/37$, which fails. Appending isolates makes the denominator
arbitrarily large while these two target counts stay fixed.

Lean checks the elimination order, minimum cover, feasible targets, exact
optimum and cross-multiplied counterexample. The
[JSON fixture](../../replay/fixtures/lindgren-sparse-design.json) uses
vertices 0 and 1 for $a$ and $b$.

## Bound using the nonisolated vertices

Write $\tau$ for the minimum cover size, $\chi$ for the number of nonempty
color classes in the cover, and $s_i$ for their sizes. For $k\ge 1$ and a
nonempty cover, splitting the classes into full blocks and a possible
remainder gives
$$
 m=\sum_i\lceil s_i/k\rceil
 \le \chi+\left\lfloor\frac{\tau-\chi}{k}\right\rfloor
 \le \lceil\tau/k\rceil+\chi-1 .
$$
The first inequality is tight given only $\tau$ and $\chi$. The sizes
$(\tau-\chi+1,1,\ldots,1)$ attain it. Proposition 10 gives
$\tau\le k\cdot\mathrm{OPT}$ because the target union covers all edges.
This yields the additive bound $m\le\mathrm{OPT}+\chi-1$.

Appendix C uses $\tau\ge n/\Delta$. A general bound is
$n_+\le(\Delta+1)\tau$ since the cover's closed neighbourhoods contain all
nonisolated vertices. Disjoint stars can attain the coefficient $\Delta+1$.
For $n_+>0$ the two bounds give
$$
 m\le\left(1+\frac{k(\Delta+1)(\chi-1)}{n_+}\right)\mathrm{OPT}
 \le\left(1+\frac{k(\Delta+1)\Delta}{n_+}\right)\mathrm{OPT}.
$$
The last inequality uses $\chi\le\Delta+1$. It recovers the printed factor
when every vertex is nonisolated, since $n_+=n$ in that case. An edgeless
graph needs zero targets. The finite example attains the additive and
floor-count bounds.

## Lean scope and replay

[SparseDesign.lean](../../OpenCausalScience/Papers/LindgrenEtAl2018/SparseDesign.lean)
proves `cover_size_le_target_capacity`,
`separates_of_independent_cover_blocks`, `support_size_le_closed_neighborhoods`,
`block_count_le_floor`, `floor_bound_attained`,
`block_count_le_ceiling_add`, `block_count_le_opt_add`,
`support_ratio_bound`, and `support_max_degree_ratio_bound`. The ratio
theorems use the support inequality as a hypothesis and clear the
denominator. The maximum-degree version also assumes the coloring bound.
The module checks the elimination order and target counts for this fixture.
Minimum-cover and optimal-coloring implementations, their running times,
and Corollary 12 are outside this formalization. [Graph-separating design and universal identification](kocaoglu-et-al-2017-cost-optimal-graph-learning.md)

```sh
lake build OpenCausalScience.Papers.LindgrenEtAl2018.SparseDesign
lake env lean replay/LindgrenSparseDesign.lean
```

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | NeurIPS 2018 and supplement | Source comparison of Algorithm 2, Theorem 11 and Appendix C | `gpt-6.3-astra` | `persistent` | The printed denominator counts all vertices. At n=37 and k=Δ=3 the factor is 73/37, below the example's ratio of two. |
