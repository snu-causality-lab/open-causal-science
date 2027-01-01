# Wienöbst, van der Zander and Liśkiewicz (2024), front-door search

<!-- topic: Adjustment -->

[Paper index](../paper-checks.md) · [CGA and Lean](../cga.md#compare-constrained-front-door-search)

Theorem 2 gives a linear-time search on a finite DAG for disjoint treatments
and outcomes and mediator bounds `I ⊆ Z ⊆ R`. Algorithm 2 filters candidates
by FD(2), then uses Algorithm 1 to find the greatest subset satisfying FD(3).
It returns that subset if it contains `I` and intercepts every directed
treatment-to-outcome path. [AAAI 2024](https://doi.org/10.1609/aaai.v38i18.30043) ·
[Extended version v4, §3](https://arxiv.org/html/2211.16468v4#S3)

## Lean statements

[`FrontdoorSearch`](../../OpenCausalScience/Papers/WienobstEtAl2024/FrontdoorSearch.lean)
uses finite graph separation and
[directed path blocking results](jeong-tian-bareinboim-2022-front-door.md).
The executable reference prunes repeatedly because deleting more outgoing
arrows preserves separation between fixed endpoints.
`greatest_candidates_eligible` proves that the candidate set satisfies FD(2)
and FD(3). `eligible_included_in_greatest` proves that it contains every other
eligible set.

For disjoint treatment and outcome sets, `find_frontdoor_set_correct` proves
that any returned set is the greatest set satisfying FD(1)–FD(3) and the
mediator bounds. `find_frontdoor_set_eq_none_iff` proves that `none` is
equivalent to the absence of a valid set.

[`ForbiddenArrivals`](../../OpenCausalScience/Papers/WienobstEtAl2024/ForbiddenArrivals.lean)
models Algorithm 1's two arrival states and deferred parent visits as
inference rules. `fd3_connection_yields_trek`
proves the collider-free reduction under FD(2). `arrived_excludes_eligible`
proves soundness of the rules, and `greatest_candidates_iff_not_arrived`
proves that their closure excludes exactly the FD(2) candidates outside the
greatest set. The paper's `O(|V| + |E|)` bound applies to its traversal.
[Algorithms 1–2](https://arxiv.org/html/2211.16468v4#S3) ·
[Theorem 1 proof, Appendix B](https://arxiv.org/html/2211.16468v4#A2)

## Figure 2

[`Figure2.lean`](../../OpenCausalScience/Papers/WienobstEtAl2024/Figure2.lean)
computes `{A, D}` with `{A, B, C, D}` allowed, including when `D` is required.
It returns `none` when `B` is required or `D` is excluded. The latent vertices
remain in the graph and outside the allowed set. [Figure 2](https://arxiv.org/html/2211.16468v4#S3.F2)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | AAAI 2024 and arXiv 2211.16468v4 | Source comparison of §3, Theorem 2 and Algorithms 1–2 | `gpt-6.3-astra` | `persistent` | The candidate restriction precedes the greatest-subset search. The output must retain the required mediators and intercept the directed paths. |
