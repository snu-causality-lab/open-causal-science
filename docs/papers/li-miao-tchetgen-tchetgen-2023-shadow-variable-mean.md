# Li, Miao and Tchetgen Tchetgen (2023), mean identification with a shadow variable

<!-- topic: Missing data -->

*Non-parametric inference about mean functionals of non-ignorable non-response data without identifying the joint distribution*, JRSS B 85(3), 913–935. This check uses the published Section 2, Assumption 1(i), Assumption 2, Equation (3), and Corollary 1. [Journal article](https://doi.org/10.1093/jrsssb/qkad047)

## Corollary 1 and the representer equation

The outcome `Y` is observed when `R = 1`. The covariates `X` and shadow variable `Z` are always observed. Suppose `Z ⟂ R | (X,Y)` and there is a function `δ(X,Z)` satisfying `E[δ(X,Z) | R = 1,X,Y] = τ(X,Y)`. Corollary 1 then gives `E[τ(X,Y)] = E[R τ(X,Y) + (1 − R) δ(X,Z)]`. The representer equation uses respondent cells. The second term in the resulting mean uses the observed `(X,Z)` distribution among nonrespondents. [Journal article, Section 2](https://doi.org/10.1093/jrsssb/qkad047)

`mean_eq_observed` proves the formula for finite rational response tables with positive respondent mass in each listed `(X,Y)` stratum. The listed values enumerate the finite supports once when interpreting the rational sums as probabilities. The proof clears the conditioning denominator in the representer equation and transports the resulting moment to the nonrespondent cells using the independence cross products. It uses Assumption 1(i) directly, which also handles constant targets for which association under Assumption 1(ii) is unnecessary. `same_observed_eq_mean` proves identification across pairs of compatible full-data laws. [Lean proof](../../OpenCausalScience/Papers/LiEtAl2023/FiniteShadowRepresenter.lean)

## A finite analogue of Example 1

`FiniteIllustration.same_observed_different_full_laws` checks two different probability tables on `Y ∈ {0, 1/2, 1}` and binary `Z`. They share the respondent masses and `P(Z=1 | Y) = 1/4 + Y/2`. The nonrespondent outcome masses are `(1/6, 1/6, 1/6)` and `(1/8, 1/4, 1/8)`, respectively. The observed tables agree, and the representer `δ(0) = −1/2, δ(1) = 3/2` recovers `E[Y] = 1/2` in each model. [Lean verification](../../OpenCausalScience/Papers/LiEtAl2023/FiniteShadowRepresenter.lean)
