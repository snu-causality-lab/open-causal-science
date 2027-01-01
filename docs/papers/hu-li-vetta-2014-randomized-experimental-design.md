# Hu, Li and Vetta (2014), randomized experimental design for causal graph discovery

<!-- topic: Experimental design -->

[Paper index](../paper-checks.md)

## One intervention on a complete skeleton

The proof of Theorem 3.1 takes the true order of a complete DAG and splits
it into consecutive runs of constant target membership. The ideal intervention's cut skeleton identifies all crossing directions. Two vertices with equal
membership in different runs have an intervening vertex of opposite
membership. Its two crossing arrows force the direction between the
endpoints by acyclicity. [NeurIPS 2014, §3.1 and Theorem 3.1](https://proceedings.neurips.cc/paper_files/paper/2014/file/8d2b9ed03b9f254b0f11c388573b7466-Paper.pdf#page=5) ·
[Run argument, p. 6](https://proceedings.neurips.cc/paper_files/paper/2014/file/8d2b9ed03b9f254b0f11c388573b7466-Paper.pdf#page=6)

[SingleExperimentRuns.lean](../../OpenCausalScience/Papers/HuLiVetta2014/SingleExperimentRuns.lean)
uses the complete DAG in index order and considers alternative complete
DAGs from injective ranks. The theorem `different_runs_are_oriented` checks
the forcing step. The converse
`reversed_in_compatible_order_iff_same_run` swaps two endpoints in one
run, leaving every crossing direction unchanged. The existing
`cut_skeleton_iff_crossing_directions` then gives
`reversed_after_cut_iff_same_run`: a compatible complete order with the
opposite arrow exists exactly when the endpoints are in the same run.
[Complete DAG and cut criterion](hauser-buhlmann-2014-active-learning.md#the-complete-graph) ·
[Intervention graph criterion](hauser-buhlmann-2012-interventional-equivalence.md)

## Five-vertex replay

For true order `A, B, C, D, E` and target `{C,D}`, the runs are
`AB | CD | E`. The theorem `five_vertex_cut_replay` filters all 120
candidate orders by their crossing arrows. It returns four orders and
exactly the two reversible edges `A–B` and `C–D`. This is a local OCS
example of the deterministic argument. The longest-run probability
bound, random experiment selection and expected experiment bound of
Theorem 3.1 are outside the Lean scope.

```sh
lake build OpenCausalScience.Papers.HuLiVetta2014.SingleExperimentRuns
```

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | NeurIPS 2014 | Source comparison of Theorem 3.1 and §3.1 | `gpt-6.3-astra` | `persistent` | The deterministic run partition is a step of the randomized proof. The expected experiment count is outside the finite replay. |
