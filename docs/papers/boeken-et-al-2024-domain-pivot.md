# Boeken, Zoeter and Mooij (2024), domain-pivot identification

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

> **Verified discrepancy** · [Appendix B, proof of Proposition 11](#appendix-b-xor-models) · The displayed XOR equations assign the target means to the two models in the reverse order from the text.

## Finite transport formula

In Proposition 11, the source supplies `P(X,Y,Z)` and the target supplies `P(X,Z)` in their respective intervention domains. Equation (8) averages the source conditional mean at `(x,z)` over the target conditional law of `Z` at `x`. [CLeaR proceedings, Proposition 11 and Eq. (8)](https://proceedings.mlr.press/v236/boeken24a/boeken24a.pdf#page=10)

`transported_mean_eq` proves the formula for finite rational probability cells. It requires nonnegative target cells, supported target `x`, source support wherever the target pivot cell has mass, and equality of the within-pivot means there. The paper's domain-pivot independence gives the stronger premise of conditional-law invariance. `target_mean_eq_of_same_pivot_marginal` proves agreement of the target means for two compatible target models. To interpret the finite sums as probability marginals, enumerate each outcome and pivot value once. [DomainPivot.lean](../../OpenCausalScience/Papers/BoekenEtAl2024/DomainPivot.lean)

## Appendix B XOR models

The finite model pair uses one binary pivot and agrees on every source joint cell and target pivot cell. Every source and target `(X,Z)` cell has mass `1/4`, while the two target conditional means differ at both values of `X`. This checks the binary witness from Appendix B. The general graphical necessity direction of Proposition 11 remains outside this proof. [Appendix B](https://proceedings.mlr.press/v236/boeken24a/boeken24a.pdf#page=19) [Lean model pair](../../OpenCausalScience/Papers/BoekenEtAl2024/DomainPivot.lean)

In this example, `d` is the fixed target deployment value and `x` is a value of the conditioning variable `X`. Either `x` gives the same mean for a fixed `d` in each model. In the displayed equations in Appendix B, model 1 switches to independent noise at the target and has conditional mean `1/2`. Model 2 keeps shared noise and has conditional mean `d` at the target deployment value `d`. The final sentence of the proof assigns the means in the opposite order. The two means still differ. [Appendix B, proof of Proposition 11](https://proceedings.mlr.press/v236/boeken24a/boeken24a.pdf#page=19)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | CLeaR 2024 | Source comparison of Proposition 11, Eq. (8) and Appendix B, p. 569 | `gpt-6.3-astra` | `persistent` | Independent target noise gives model 1 mean 1/2. Shared noise gives model 2 mean d. The final line interchanges the two means. |
