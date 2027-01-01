# Schubert et al. (2026), background knowledge during causal discovery

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)

*Integrating Background Knowledge for Scalable Causal Discovery*,
NeurIPS 2026. The formalization uses the authors' paper version
arXiv:2607.10456v2 (5 November 2026), Algorithms 2–3 and Figure 1.
The checked PDF has SHA-256
`13df8ec393e1a7e138ac463984d6432c9ff8c39bf868185d66c76dd0a9321518`.
PC-BK assumes an exact CI oracle from a causally sufficient faithful
DAG and consistent background knowledge about direct arrows, adjacencies
and gaps.
[Conference record](https://openreview.net/forum?id=GBk2ivbt6U) ·
[Paper v2](https://arxiv.org/abs/2607.10456v2) ·
[Author project](https://matyasch.github.io/bk/)

## Why a known gap still needs a separating set

[KnownGaps.lean](../../OpenCausalScience/Papers/SchubertEtAl2026BK/KnownGaps.lean)
checks the graph facts behind the second pass of PC-BK.
`gap_has_candidate_separator` supplies a parent set of one endpoint if
the candidate restrictions keep the true parents. An unshielded triple
is a collider exactly when the separator for the outside pair excludes
the middle, as checked by `gap_separator_marks_unshielded_collider`.
In Figure 1's $X\to V\to Y$ chain, the empty set leaves the endpoints
connected and $\{V\}$ separates them. The graph has a noncollider at $V$.

CGA's `pc_with_background_knowledge` pairs a PC-stable first pass
with a missing-separator pass and Meek closure. The Figure 1 replay
supplies `gaps=[("X", "Y")]`, checks that the missing-pair queries
follow the first-pass queries, records the separator `("V",)`, and
reads the unoriented chain `X — V — Y` from the returned MPDAG.
The Lean checks cover parent-set existence and collider readout.
The full MPDAG recovery in Theorem 3.1 and the other BK algorithms
remain separate. [Figure 1 and Algorithms 2–3, p. 4](https://arxiv.org/pdf/2607.10456v2#page=4)

From the OCS checkout, build the Lean statements and chain example.

```sh
lake build +OpenCausalScience.Papers.SchubertEtAl2026BK.KnownGaps
```

From the CGA checkout, replay the Figure 1 chain.

```sh
python -m pytest tests/python/test_schubert_discovery.py -k known_gap_in_figure_one
```

## Review history

| Reviewed (YYYY-MM-DD) | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-31 | arXiv:2607.10456v2 | PC-BK missing separating sets and Figure 1 | not recorded | not recorded | [Figure 1 and replay](#why-a-known-gap-still-needs-a-separating-set) |
| 2027-01-01 | NeurIPS 2026, arXiv 2607.10456v2 | Source comparison of Algorithms 2–3 and Figure 1 | `gpt-6.3-astra` | `persistent` | A known nonadjacency can still need a separating set for collider orientation. The local check stops short of Theorem 3.1. |
