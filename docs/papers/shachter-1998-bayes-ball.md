# Shachter (1998), Bayes-ball

<!-- topic: Graph separation -->
<!-- topic-anchor: finite-dag-and-ancestral-graph-separation -->

[Paper index](../paper-checks.md)

[Shachter (1998)](https://web.stanford.edu/~shachter/pubs/bayesbl.pdf) gives the directional Bayes-ball search. The [Lean DAG worklist](../../OpenCausalScience/Papers/KimEtAl2026/BayesBallCorrectness.lean) proves reachability is equivalent to connection by a vertex-simple active path with the stated endpoint conventions.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | UAI 1998, author PDF | Source comparison of the direction-sensitive Bayes-ball rules | `gpt-6.3-astra` | `persistent` | Direction of arrival and evidence status govern propagation. The cited implementation checks the path criterion for DAGs. |
