# Anand et al. (2023), cluster DAGs

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

> **Verified discrepancy** · [Figure 1(d)](#figure-1) · The dashed X↔Z in the drawing has no cross-cluster witness in Figure 1(a); the directed cycle still makes the partition inadmissible.

Tara V. Anand, Adèle H. Ribeiro, Jin Tian and Elias Bareinboim,
*Causal Effect Identification in Cluster DAGs*, AAAI 2023, pp. 12172–12179.
[Proceedings DOI](https://doi.org/10.1609/aaai.v37i10.26435) ·
[Proceedings PDF hosted by Jin Tian](https://faculty.sites.iastate.edu/jtian/files/inline-files/aaai-23.pdf)

## Definition 1

[ClusterQuotient.lean](../../OpenCausalScience/Papers/AnandEtAl2023/ClusterQuotient.lean)
constructs the mixed graph over a finite block map. A surjective block map gives
a partition into nonempty blocks. For edges between distinct blocks,
`quotient_directed_edge_iff` and `quotient_bidirected_edge_iff` establish the
two micro-edge witness equivalences in Definition 1 for arbitrary finite arc
lists. The two edge types are checked separately, so a bow is retained when
both kinds of witness exist. A C-DAG further requires an acyclic directed quotient.
`singleton_sccs_iff` relates the finite component check to the absence of
mutually reachable distinct vertices. [Definition 1, p. 12174](https://faculty.sites.iastate.edu/jtian/files/inline-files/aaai-23.pdf#page=3)

## Figure 1

The input in Figure 1(a) has directed edges $D\to X\to S\to Y$,
$A\to C$, $A\to Y$, $B\to C$, and $C\to Y$. Its bidirected edges
are $D\leftrightarrow C$, $B\leftrightarrow X$, and $C\leftrightarrow Y$.
The caption and Remark 2 set the partitions below. The identification
discussion on p. 12177 repeats panel (b)'s $Z$ for panel (c), which would
assign $B$ to two blocks.
[Figure 1 and caption](https://faculty.sites.iastate.edu/jtian/files/inline-files/aaai-23.pdf#page=3) ·
[Remark 2](https://faculty.sites.iastate.edu/jtian/files/inline-files/aaai-23.pdf#page=4) ·
[Identification discussion](https://faculty.sites.iastate.edu/jtian/files/inline-files/aaai-23.pdf#page=6)

| Panel | Non-singleton blocks | Directed quotient | Bidirected quotient |
|---|---|---|---|
| (b) | $Z=\{A,B,C,D\}$ | X→S, S→Y, Z→X, Z→Y | X↔Z, Y↔Z |
| (c) | $W=\{S,B\}$, $Z=\{A,C\}$ | D→X, X→W, W→Y, W→Z, Z→Y | D↔Z, X↔W, Y↔Z |
| (d) | $W=\{S,B\}$, $Z=\{A,C,D\}$ | X→W, W→Y, W→Z, Z→X, Z→Y | X↔W, Y↔Z |

`figure1b_quotient` and `figure1c_quotient` compute the edge types and
check admissibility. `figure1d_quotient_and_cycle` verifies the cycle
$X\to W\to Z\to X$ from the micro-arrows $X\to S$, $B\to C$, and $D\to X$.
The graph in panel (d) also draws $X\leftrightarrow Z$. In panel (a),
the only bidirected edge at $X$ is $X\leftrightarrow B$, and $B$ belongs to
$W$. The bidirected $D\leftrightarrow C$ is internal to $Z$ in this
partition. The extra dashed edge has no bearing on the directed cycle.

`figure1b_separation` checks that $S$ and $Z$ are connected marginally
and separated given $X$. The paper uses d-separation for
these queries. Lean applies its mixed-graph separation checker. The Causal
Graph Algorithms (CGA) regression in `tests/python/test_cluster_dag.py`
also calls the identification API. The general transfer of
separation across compatible micrographs, the front-door effect formula
in panel (b), and nonidentification in panel (c) have separate proof
obligations here. [Theorem 1](https://faculty.sites.iastate.edu/jtian/files/inline-files/aaai-23.pdf#page=5) ·
[Theorem 6 and the Figure 1 discussion](https://faculty.sites.iastate.edu/jtian/files/inline-files/aaai-23.pdf#page=6)

From the Open Causal Science repository root, run

```sh
lake build OpenCausalScience.Papers.AnandEtAl2023.ClusterQuotient
```

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | AAAI 2023, pp. 12172–12179 | Source comparison of Definition 1 and Figure 1(a–d) | `gpt-6.3-astra` | `persistent` | Panel (d) places B with S. The dashed X–Z arc lacks a witness in (a), while Z→X→W→Z still violates acyclicity. |
