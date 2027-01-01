# Sun et al. (2026), VISTA modular subgraph integration

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)

> **Verified discrepancy** · [Appendix C, Algorithm 2](#progress-of-the-printed-fas-loop) · The printed loop makes no progress on a directed triangle because it omits the prose branch for graphs with neither a source nor a sink.

VISTA learns local structures on estimated Markov blankets, merges
directions by weighted votes, and removes cycles. This record uses
the preprint arXiv:2601.21014v2.
[arXiv v2](https://arxiv.org/abs/2601.21014v2)

## Blanket coverage and opposite votes

[Integration.lean](../../OpenCausalScience/Papers/SunEtAl2026VISTA/Integration.lean)
checks Proposition 3.1 for the graphical collider blanket. Every
original edge belongs to the subgraph induced by either endpoint
and its blanket. The proof applies in particular to DAGs. It concerns the true
induced graphs. Marginalizing variables outside a blanket can add
edges and local statistical learners introduce additional assumptions.

For positive occurrence in Eq. (2), represent the scalar confidence
and threshold in common integer units. Lean proves that both directions
can pass only if the threshold is at most half the confidence. If the
vote counts are equal, that condition is sufficient as well. The
confidence is an input to this result. The exponential model for the
confidence, concentration bounds and consistency claim are outside the proof.
[Proposition 3.1](https://arxiv.org/pdf/2601.21014v2#page=3) · [Eq. (2)](https://arxiv.org/pdf/2601.21014v2#page=5)

## Progress of the printed FAS loop

On a directed triangle with positive edge weights, no vertex is a source
or sink. Lean checks this guard explicitly. The printed first loop of
Algorithm 2 has no update for that input, so it cannot reach its
cycle-deletion stage. Appendix C's prose supplies the missing case by
selecting a vertex of largest absolute degree imbalance when there is
neither a source nor a sink. This discrepancy concerns the displayed
pseudocode. Figure 2 passes the threshold to `WV` before calling
`post_prune`. Algorithm 1 and §3.1 explicitly place filtering after FAS.
[Appendix C](https://arxiv.org/pdf/2601.21014v2#page=19) ·
[Figure 2](https://arxiv.org/pdf/2601.21014v2#page=5) ·
[Algorithm 1](https://arxiv.org/pdf/2601.21014v2#page=17)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | arXiv 2601.21014v2 | Source comparison of Proposition 3.1 and Appendix C, pp. 18–19 | `gpt-6.3-astra` | `persistent` | **Corrected.** Proposition 3.1 and Eq. (2) are on pp. 3 and 5. The prose selects an imbalance maximizer in the residual case. Lines 3–10 of Algorithm 2 update only inside the source-or-sink branch. |
