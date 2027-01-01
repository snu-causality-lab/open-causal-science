# Jahn, Karnik and Schulman (2025), causal identification in time series

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

> **Verified discrepancy** · [Figure 3, uniqueness](#figure-3-and-the-pre-intervention-layer) · The displayed outer forest permits both the published singleton inner forest and a three-vertex inner forest with the same root.

[PeriodicSegments.lean](../../OpenCausalScience/Papers/JahnKarnikSchulman2025/PeriodicSegments.lean)
instantiates directed and bidirected lagged edge templates in a finite
induced segment and proves translation of a single lagged edge.
The graph checks use Def. 9's printed all-treatment condition and a
single common root. The general reduction to a bounded past window in
Theorem 1 and Proposition 1 remains a separate proof obligation.

[CLeaR 2025 proceedings, Definitions 1–3 and 6–9](https://proceedings.mlr.press/v275/jahn25a.html)

## Figure 3 and the pre-intervention layer

The target is $P(X_{2,2}\mid\mathrm{do}(X_{1,1}))$. With layers 0–2,
`figure3_hedge` verifies the displayed outer vertex set
${X_{0,0},X_{1,1},X_{2,1},X_{2,2}}$ and singleton inner forest
${X_{2,2}}$. The directed and bidirected chains through
$X_{0,0},X_{2,1},X_{2,2}$ also form an inner forest with the same root,
as `figure3_another_inner_forest` verifies. Thus both pairs meet the
printed conditions. When the graph starts at layer 1,
$X_{1,1}$ has no incident bidirected edge.
`figure3_no_single_root_hedge_after_cut` proves the obstruction
disappears for the checked single-root hedge predicate.

[Proceedings PDF, Figure 3](https://raw.githubusercontent.com/mlresearch/v275/main/assets/jahn25a/jahn25a.pdf#page=6)

## The all-treatment condition in Definition 9

In the bow $X\to Y$, $X\leftrightarrow Y$ with an independent isolated
treatment $W$, any C-forest containing both $X$ and $W$ would have to
connect them by bidirected edges. This is impossible. Nevertheless the
query $P(Y=1\mid\mathrm{do}(X=1,W=1))$ is nonidentified.
`positive_bows_with_isolated_treatment_disagree` gives two normalized
binary models with all observed cells $1/8$ and effects $5/8$ and $9/16$.
The models can be replicated independently in successive layers.
`independent_layers_agree` proves agreement on finite products of the
observational layer probabilities. This example concerns the
all-treatment requirement used by Lemma 1. It leaves the finite-window
claim with a different hedge criterion to be checked.

[Proceedings PDF, Definition 9 and Lemma 1](https://raw.githubusercontent.com/mlresearch/v275/main/assets/jahn25a/jahn25a.pdf#page=5)

## Review history

Reviewed proceedings or journal PDF SHA-256 `08afcaabcfbca25a29d14923eebea9858cd53c47a4b69471595399b4e9411da6`.

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-18 | [CLeaR 2025 proceedings](https://proceedings.mlr.press/v275/jahn25a.html) | Definition 9, Lemma 1 and Figure 3. Checked the two inner forests and the isolated-treatment example. | `gpt-6.2-sol` | `ultra` | [Figure 3](#figure-3-and-the-pre-intervention-layer) · [Definition 9](#the-all-treatment-condition-in-definition-9) |
| 2027-01-01 | CLeaR 2025, PMLR 275 | Source comparison of Definition 9 and Figure 3 | `gpt-6.3-astra` | `persistent` | The text says the hedge is unique. The alternate inner forest addresses that uniqueness claim, leaving the displayed witness available. |
