# Li, Miao and Tchetgen Tchetgen (2023), mean identification with a shadow variable

<!-- topic: Missing data -->

[Paper index](../paper-checks.md)

*Non-parametric inference about mean functionals of non-ignorable non-response data without identifying the joint distribution*, JRSS B 85(3), 913–935. This check uses the published Section 2, Assumption 1(i), Assumption 2, Equation (3), and Corollary 1. [Journal article](https://doi.org/10.1093/jrsssb/qkad047)

## Corollary 1 and the representer equation

The outcome `Y` is observed when `R = 1`. The covariates `X` and shadow variable `Z` are always observed. Assume positive respondent mass in the relevant `(X,Y)` cells, `Z ⟂ R | (X,Y)`, and a function `δ(X,Z)` satisfying `E[δ(X,Z) | R = 1,X,Y] = τ(X,Y)`. Corollary 1 gives `E[τ(X,Y)] = E[R τ(X,Y) + (1 − R) δ(X,Z)]`. The observed law records the full `(X,Y,Z)` cells when `R = 1` and the `(X,Z)` margins when `R = 0`.

`mean_eq_observed` proves the formula for finite rational response tables with positive respondent mass in each `(X,Y)` cell. The lists enumerate the supports once when the sums are interpreted as probabilities. The proof uses the cross-product form of Assumption 1(i). For two compatible full laws with the same observed cells, `same_observed_eq_mean` uses a representer for the first law in both because their respondent cells coincide. [Lean proof](../../OpenCausalScience/Papers/LiEtAl2023/FiniteShadowRepresenter.lean)

## A finite analogue of Example 1

`FiniteIllustration.same_observed_different_full_laws` checks two different probability tables on `Y ∈ {0, 1/2, 1}` and binary `Z`. They share respondent outcome masses `1/6` at each value and `P(Z=1 | Y) = 1/4 + Y/2`. The nonrespondent outcome masses are `(1/6, 1/6, 1/6)` and `(1/8, 1/4, 1/8)`, respectively. The observed tables agree, and the representer `δ(0) = −1/2, δ(1) = 3/2` recovers `E[Y] = 1/2` in each model. The respondent mean also happens to be `1/2` in this symmetric example. [Lean verification](../../OpenCausalScience/Papers/LiEtAl2023/FiniteShadowRepresenter.lean)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | JRSS B 85 (2023), published §2 | Source comparison of Assumptions 1(i) and 2, Eq. (3) and Corollary 1 | `gpt-6.3-astra` | `persistent` | The representer equation conditions on response and the outcome. Identification of the mean need not recover the joint distribution. |
