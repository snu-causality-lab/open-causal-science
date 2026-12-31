# Schubert et al. (2026), background knowledge during causal discovery

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)

*Integrating Background Knowledge for Scalable Causal Discovery*,
NeurIPS 2026. The formalization uses the authors' paper version
arXiv:2607.10456v2, Algorithms 2–3 and Figure 1. PC-BK assumes an exact
CI oracle from a causally sufficient faithful DAG and consistent
background knowledge about direct arrows, adjacencies and gaps.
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

CGA's oracle implementation pairs a PC-stable first pass with this
missing-separator pass and existing Meek closure. The Lean checks cover
the parent-set existence and collider readout separately from the full
MPDAG recovery in Theorem 3.1. SNAP-BK, MB-by-MB-BK, LDECC-BK and LOAD-BK
are separate algorithms.

## Review history

| Reviewed (YYYY-MM-DD) | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-31 | arXiv:2607.10456v2 | PC-BK missing separating sets and Figure 1 | not recorded | not recorded | `KnownGaps.lean` and finite oracle comparisons in CGA |
