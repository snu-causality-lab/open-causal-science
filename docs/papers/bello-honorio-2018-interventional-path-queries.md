# Bello and Honorio (2018), interventional path queries

<!-- topic: Experimental design -->

[Paper index](../paper-checks.md)

Bello and Honorio give an interventional method for learning DAGs in *Computationally and statistically efficient learning of causal Bayes nets using path queries*, NeurIPS 2018. Figure 2 uses a chain on three vertices and the same chain with a forward shortcut to show that path queries alone determine the transitive reduction. Algorithm 1 reduces the graph formed by the positive answers. Definition 3's probabilistic oracle requires accuracy for parent pairs and pairs without a directed path. For the chain, this allows the oracle to omit the positive answer for the indirect path from A to C. [Published paper, pp. 4–5](https://proceedings.neurips.cc/paper/2018/file/a0b45d1bb84fe1bedbb8449764c4d5d5-Paper.pdf#page=4)

## Three-vertex path queries

[`PathQueries.lean`](../../OpenCausalScience/Papers/BelloHonorio2018/PathQueries.lean) considers every directed graph compatible with the fixed order `A, B, C`. The positive-answer graph can contain a direct `A → C` edge. The reduction removes that edge if `A → B → C` is present.

- `reduction_preserves_reachability` shows that the reduction preserves all strict directed path queries.
- `reduction_leaves_no_two_step_alternative` shows that no remaining edge is the shortcut of a two-edge path.
- `figure2_reachability_agrees` shows that the chain and its shortcut extension have the same strict directed reachability. `chain_reduces` verifies the chain output for both answers about the shortcut.

The three-vertex claims use exact Boolean relations. General reduction, the statistical oracle, and the sample-complexity results are outside this proof. The [shared replay](../../replay/PathQueriesAndLLC.lean) exports the positive answers and reduced edges for both choices.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | NeurIPS 2018 | Source comparison of Definition 3, Figure 2 and Algorithm 1 | `gpt-6.3-astra` | `persistent` | The two graphs agree on reachability. The three-node example does not establish statistical query accuracy. |
