# Witte et al. (2020), efficient adjustment

<!-- topic: Adjustment -->
<!-- index-anchor: witte-et-al-2020-figure-2b -->
<!-- index-anchor: witte-et-al-2020-figure-2f -->

[Paper index](../paper-checks.md)

> **Verified counterexample** · [Figure 2B, adjustment claim](#figure-2b) · The drawn graph admits no valid adjustment set for the stated treatment and outcome.

> **Verified discrepancy** · [Figure 2F, projection and O-set](#figure-2f) · The printed projection contains two extra arrows, and the box marks a variable outside the O-set. The panel’s adjustment conclusion still follows.

## The O-set in the forbidden projection

[ForbiddenProjection.lean](../../OpenCausalScience/Papers/WitteEtAl2020/ForbiddenProjection.lean) proves `o_set_iff_projected_parent`, the graph equality of [Proposition 10](https://jmlr.org/papers/volume21/20-175/20-175.pdf#page=10) for finite DAGs. Treatments and outcomes are disjoint, and every outcome descends from a treatment. Under these assumptions, the parents of causal nodes outside the forbidden set are exactly the retained parents of outcomes in the forbidden projection, after excluding treatments and outcomes. The proof uses the directed part of Definitions 4–5 and covers arbitrary treatment and outcome sets. The main reverse step starts a proper causal path at the last treatment on a directed prefix. The result concerns the graph construction. Adjustment validity and variance comparisons are separate results.

## Figure 2B

*On Efficient Adjustment in Causal Graphs*, JMLR 21(246), Figure 2B (p. 8) and the text immediately after Proposition 6 (p. 9). The publisher PDF has SHA-256 `76b259d4937132f22b76899a81cdbd0a37299276eaddc05453b9b62adc160733`. [Publication and PDF](https://jmlr.org/papers/v21/20-175.html)

The text includes panel B among the panels with a valid adjustment set. The drawing has `X₁ → V₁ ← V₂ → Y → X₂` and boxes `V₂`. With treatments `{X₁, X₂}` and outcome `Y`, the corrected conclusion is that panel B admits no valid adjustment set. The proper noncausal path `X₂ ← Y` has no interior vertex, so it remains open under every allowed conditioning set. The absence of directed treatment-to-outcome paths also puts the panel outside the descendant premise of Proposition 6.

[Figure2B.lean](../../OpenCausalScience/Papers/WitteEtAl2020/Figure2B.lean) proves the two directed reachability exclusions in `WitteFigure2B.noDirectedTreatmentToOutcome`. It checks all four candidates in `WitteFigure2B.candidateSetsFailToSeparate`. The mathematical conclusion about adjustment uses the graphical criterion with these checked premises. The CGA paper review recorded the discrepancy before this Lean check.

## Figure 2F

In panel F, Definition 5 removes `V₂` for the treatments `{X₁, X₂}` and outcome `Y`. Every directed path from `V₁` to `X₂` or `Y` visits the retained `X₁`. Definition 4 therefore gives the four projected arrows `V₁ → X₁`, `X₁ → X₂`, `X₁ → Y` and `X₂ → Y`, together with `X₂ ↔ Y`. [Definitions 4–5 and Figure 2F](https://jmlr.org/papers/volume21/20-175/20-175.pdf)

Both drawings box `V₁` as an O-set member. The causal nodes are `V₂` and `Y`, whose parents are all forbidden. Definition 1 therefore gives the empty set. [Definition 1 and Figure 2F](https://jmlr.org/papers/volume21/20-175/20-175.pdf)

[Figure2F.lean](../../OpenCausalScience/Papers/WitteEtAl2020/Figure2F.lean) checks the complete edge relations in `WitteFigure2F.directedEdges` and `WitteFigure2F.bidirectedEdges`. It excludes the two additional arrows printed in the projection. The remaining `X₂ ↔ Y` and the original directed edge `X₂ → Y` give the paper's adjustment conclusion by Proposition 6. The CGA paper review recorded both the projection discrepancy and the adjustment conclusion before this Lean check.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-19 | [JMLR 21(246)](https://jmlr.org/papers/volume21/20-175/20-175.pdf) | Definitions 1, 4–5, Propositions 6 and 10 and Figure 2B/F. Rechecked the lack of adjustment, the projected arrows and the printed boxes. | `gpt-6.2-sol` | `ultra` | [Figure 2B](#figure-2b) · [Figure 2F](#figure-2f) |
| 2027-01-01 | JMLR 21(246), 2020 | Source comparison of Figures 2B and 2F, Definition 1 and Propositions 6 and 10 | `gpt-6.3-astra` | `persistent` | Panel B contains Y → X₂. Panel F boxes V₁ and shows extra arrows in the projection. Its adjustment conclusion is separate from these drawing issues. |
