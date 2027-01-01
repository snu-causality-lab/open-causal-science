# Yvernes et al. (2025), causal calculus for cyclic Cluster-DAGs

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

Definition 1 gives a typed quotient of an acyclic directed mixed graph
by a partition. A directed or bidirected edge is present between
clusters exactly when a micro edge of that type connects them. This
includes edges within a cluster. Each type of self-loop in the quotient
requires two distinct micro vertices. Proposition 4 excludes directed
cycles made entirely of singleton clusters. For arbitrary mixed-graph
inputs, compatibility also excludes a singleton bidirected self-loop by
Definition 1. [NeurIPS proceedings, Definition 1](https://proceedings.neurips.cc/paper_files/paper/2025/file/69078488008b859a347ed36bc6531453-Paper-Conference.pdf#page=3) · [Proposition 4](https://proceedings.neurips.cc/paper_files/paper/2025/file/69078488008b859a347ed36bc6531453-Paper-Conference.pdf#page=14)

## Micro-graph separation and edge inclusion

Theorems 2–3 give a criterion for each rule in terms of the unfolded
graph and relate it to Pearl’s graphical test in every compatible
micro graph. Theorem 5 states the test on an individual micro graph,
conditioning on the micro vertices in $W\cup Z$. For Rule 3
compute the ancestors of $Z$ after cutting incoming arrowheads at $W$ in
that micro graph. Then cut incoming arrowheads at treatment vertices
outside that ancestor set. The extra cut can split a cluster.
[Theorem 2](https://proceedings.neurips.cc/paper_files/paper/2025/file/69078488008b859a347ed36bc6531453-Paper-Conference.pdf#page=7) · [Appendix B.4](https://proceedings.neurips.cc/paper_files/paper/2025/file/69078488008b859a347ed36bc6531453-Paper-Conference.pdf#page=20)

[RuleThreeMonotonicity.lean](../../OpenCausalScience/Papers/YvernesEtAl2025/RuleThreeMonotonicity.lean)
proves that fixed cuts preserve marked-edge inclusion for Rules 1 and 2.
The outgoing cut in Rule 2 deletes directed arrows with tails at the
treatment. For Rule 3, a larger micro graph can have more ancestors of
$Z$ after the fixed cut at $W$. Its additional incoming cut therefore
deletes arrowheads at fewer treatment vertices.
`rule_three_walk_connected_mono` proves that an active walk in the
smaller graph after surgery stays active in the larger graph after its
own surgery. The conditioning set stays fixed.

This gives a graph argument for testing one saturated micro graph per
total topological order. Include each quotient-permitted forward
directed edge and each permitted bidirected edge between distinct
vertices. A required arrow from $A$ to $B$ can occur in that order
exactly when the first position of $A$ precedes the last position of
$B$. For $A=B$ this requires at least two vertices. Keep the orders
whose saturated graphs realize every required edge. Every compatible
micro graph is contained in the saturation for one of its topological
orders, so its graphical failure persists there. The Lean proof covers
cuts and active walks under edge inclusion. Enumeration of orders,
compatibility testing, and the probability-level calculus are separate
from this proof.

## Examples in the proceedings

- In Figures 2(c,f) and Example 3, the two eligible arrows
  $A_1\to B_2$ and $B_2\to Z_1$ together make a cycle with the required
  $Z_1\to A_1$. The unfolded graph can show a connection after the
  outgoing cut at $Z_1$ even though the Rule 2 premise holds across
  compatible graphs. [Figures 2(c,f)](https://proceedings.neurips.cc/paper_files/paper/2025/file/69078488008b859a347ed36bc6531453-Paper-Conference.pdf#page=5) · [Example 3](https://proceedings.neurips.cc/paper_files/paper/2025/file/69078488008b859a347ed36bc6531453-Paper-Conference.pdf#page=8)
- Figure 4(b) connects $X_1$ and $Y_1$ via
  $X_1\to A_2\leftarrow A_1\to Y_1$ given $Z^1_1,Z^2_1$. With two
  micro vertices in $A$, Figure 4(c) has a single compatible graph up to
  relabeling within $A$, in which that conditioning separates them.
  [Figure 4](https://proceedings.neurips.cc/paper_files/paper/2025/file/69078488008b859a347ed36bc6531453-Paper-Conference.pdf#page=9) · [Example 4](https://proceedings.neurips.cc/paper_files/paper/2025/file/69078488008b859a347ed36bc6531453-Paper-Conference.pdf#page=8)
- In Figure 8, a putative connection given $Z$ in the unfolded graph
  requires a path from $A_1$ to $Z_1$, incompatible with the required
  $Z_1\to A_1$. [Figure 8](https://proceedings.neurips.cc/paper_files/paper/2025/file/69078488008b859a347ed36bc6531453-Paper-Conference.pdf#page=21)

From the Open Causal Science repository root, build the Lean module.

```sh
lake build +OpenCausalScience.Papers.YvernesEtAl2025.RuleThreeMonotonicity
```

The CGA regressions cover Figures 2(c,f), 4 and 8 and the order of the
Rule 3 cuts. [CGA tests at `a55e664`](https://github.com/snu-causality-lab/cga/blob/a55e6643a0b0ff882cd49c9649d0bb91c4e316d0/tests/python/test_cyclic_cluster_dag.py)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | NeurIPS 2025 and technical appendix | Source comparison of Definition 1 and Appendix Proposition 4 | `gpt-6.3-astra` | `persistent` | **Corrected.** The proof excludes directed cycles among singleton clusters. A bidirected self-loop likewise needs distinct micro endpoints under the definition. Example 4 is on PDF p. 8 and Figure 4 on p. 9. |
