# LaPlante and Perković (2024), conditional adjustment

<!-- topic: Adjustment -->

Definition 1 identifies the conditional response by weighting `P(Y | X,Z,S)`
with `P(S | Z)`. Definition 2 and Theorem 3 concern MPDAGs. Definition 7
and Theorem 9 give the PAG criterion. Both require `Z` disjoint from the
possible descendants of `X`. The paper works under positivity.
[AISTATS proceedings and supplement](https://proceedings.mlr.press/v238/laplante24a.html)

## Conditional functional

[ConditionalAdjustment.lean](../../OpenCausalScience/Papers/LaPlantePerkovic2024/ConditionalAdjustment.lean)
proves the finite mass identity in `conditional_adjustment`. It partitions
the interventional joint event by the distinct cells of `S`. Given the
outcome exchange identity at each cell, invariance of the covariate masses
and positive evidence mass, the resulting ratio is exactly Definition 1's
weighted observational formula. The model premises are explicit.

The Lean theorem checks the probability step. Deriving the exchange and
invariance premises from the graphical criterion, the necessity direction,
and the explicit MPDAG/PAG adjustment-set constructions of Theorems 5 and
10 are open in OCS. The public CGA checker and constructor have separate
tests against source examples, PAG visibility controls and finite laws.
[CGA contract and tests at `61cc073`](https://github.com/snu-causality-lab/cga/blob/61cc073a94cba296da1a539e0325eec16d5e355c/docs/reference/CONDITIONAL_ADJUSTMENT.md)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | AISTATS 2024, PMLR 238 | Source comparison of Definitions 1, 2 and 7 and Theorems 3 and 9 | `gpt-6.3-astra` | `persistent` | The weights condition on Z. The MPDAG and PAG criteria restrict possible descendants and require the stated support. |
