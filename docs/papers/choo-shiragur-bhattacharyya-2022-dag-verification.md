# Choo, Shiragur and Bhattacharyya (2022), verification of causal DAGs

<!-- topic: Experimental design -->

[Paper index](../paper-checks.md)

The input to verification is a proposed DAG in an observational Markov
equivalence class. An ideal intervention identifies the orientation of
each edge with exactly one endpoint targeted. Theorem 9 characterizes
verification by cuts of the proposed DAG's covered edges that are still
undirected. Theorem 11 minimizes the number of singleton interventions
by a minimum vertex cover. Theorem 13 states polynomial-time optimization
of Eq. (1), with $\alpha,\beta\ge 0$. Its proof uses a minimum-weight
cover with atomic vertex cost $\alpha w(v)+\beta$.
[NeurIPS 2022, §3.1](https://proceedings.neurips.cc/paper_files/paper/2022/file/5340b0c0b76dc0115f5cc91c20c1251d-Paper-Conference.pdf#page=6) ·
[Eq. (1) and Theorem 13](https://proceedings.neurips.cc/paper_files/paper/2022/file/5340b0c0b76dc0115f5cc91c20c1251d-Paper-Conference.pdf#page=7)

## Covered edges and verification

[AtomicVerification.lean](../../OpenCausalScience/Papers/ChooEtAl2022/AtomicVerification.lean)
proves the one-incoming-covered-edge property and the undirected forest
criterion of Lemma 17(1). In each nonempty vertex restriction a vertex of
maximum DAG rank has at most one neighbor in the covered-edge graph.

`verifies_iff_separates_covered` proves both directions of the ideal-cut
criterion. A missed covered edge admits a reversal that preserves the
observational signature and all exposed directions. Conversely, the
first covered reversal in the existing Chickering transformation
would reverse an exposed edge if a different equivalent DAG matched all
known cuts. `verifies_iff_cut_skeletons` identifies this criterion with
equality of the cut skeletons in the observational class.
`unresolved_covered_iff_opposite_extension` identifies the covered
arrows left undirected by any previously known cuts.
[Published supplement, Appendix E](https://proceedings.neurips.cc/paper_files/paper/2022/file/5340b0c0b76dc0115f5cc91c20c1251d-Supplemental-Conference.pdf#page=18)

`atomic_verifies_iff_vertex_cover` gives the admissible singleton sets.
`optimal_atomic_iff_minimum_weight_cover` identifies their objective
minimizers among duplicate-free selections.
`atomic_objective_eq_transformed_weight` checks the exact Eq. (1)
conversion for rational costs and coefficients. The polynomial
running-time proof and a forest dynamic-program implementation remain
open here, as do the bounded-size and adaptive search results.

## Star replay

[WeightedStar.lean](../../OpenCausalScience/Papers/ChooEtAl2022/WeightedStar.lean)
checks all 16 subsets of vertices on the four-vertex out-star
$0\to1,0\to2,0\to3$. Each selected vertex receives a separate singleton
intervention. Direct cut-skeleton and collider signatures against the
four compatible star orientations agree with the vertex-cover
criterion. Nine selections verify the star. The unique
cardinality optimum is $\{0\}$, while for costs $(10,1,1,1)$ the unique
cost optimum is $\{1,2,3\}$. Its transformed cost for
$\alpha=\beta=1$ is $6$.
[Lean replay](../../replay/ActiveVerificationAndComponentProduct.lean) ·
[Expected output](../../replay/fixtures/active-verification-and-component-product.json)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | NeurIPS 2022 | Source comparison of Theorems 9, 11 and 13, Lemma 17 | `gpt-6.3-astra` | `persistent` | The vertex-cover characterization applies to verification with atomic interventions. The star values describe a particular cost instance. |
