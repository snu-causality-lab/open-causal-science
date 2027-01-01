# Miao, Geng and Tchetgen Tchetgen (2018), identification with confounder proxies

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

*Identifying causal effects with proxy variables of an unmeasured confounder*, Biometrika 105(4), 987–993. The check covers the categorical-confounder result in Section 2, Equations (1), (2) and (5). [Journal article](https://doi.org/10.1093/biomet/asy038) · [Author manuscript, arXiv v4](https://arxiv.org/pdf/1609.08816v4#page=3)

## Equal finite proxy and confounder supports

Let `X` be treatment, `Y` outcome, `U` an unobserved confounder, and `Z, W` the proxies. For a fixed treatment level `x` with positive `P(Z=z, X=x)` in each conditioning cell, the paper assumes equal support sizes for `W`, `Z` and `U`, together with `W ⟂ (Z,X) | U`, `Z ⟂ Y | (U,X)` and invertibility of `P(W | Z,x)`. When the causal model gives `P(y | do(x)) = ∑ᵤ P(y | u,x)P(u)`, Equation (5) recovers that probability as `P(y | Z,x) P(W | Z,x)⁻¹ P(W)`. The proxy matrix has rows indexed by `W` and columns by `Z`. [Equation (5)](https://arxiv.org/pdf/1609.08816v4#page=4)

`proxy_conditional_factorization` and `outcome_conditional_factorization` derive the two conditional matrix products by summing latent cells and dividing by the positive observed conditioning masses. `interventional_mass_eq_observed` then uses the determinant of the observed proxy matrix to justify the cancellation in Equation (5). `same_observed_eq_interventional_mass` proves that two latent models with equal observed margins give the same answer. [Lean proof](../../analysis/OpenCausalScienceAnalysis/Identification/FiniteProxyIdentification.lean)

The finite rational model expresses the two conditional independences through marginal kernel factorizations. Its target is the stated latent-standardization sum.

## A binary example

In `BinaryIllustration`, treatment and each proxy match the uniform binary confounder with probability `3/4`. Given the confounder, treatment and `Z` are independent. The outcome risks for confounder levels 0 and 1 are `(1/5, 2/5)` under treatment 0 and `(3/5, 4/5)` under treatment 1. `proxy_determinant` checks that the observed determinant is `1/5` in both treatment arms. `recovered_outcome_masses` applies Equation (5) to recover risks of `3/10` and `7/10`. [Lean verification](../../analysis/OpenCausalScienceAnalysis/Identification/FiniteProxyIdentification.lean)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | Biometrika 105 (2018) and arXiv 1609.08816v4 | Source comparison of §2, Eqs. (1), (2) and (5) | `gpt-6.3-astra` | `persistent` | The finite inverse formula requires the stated proxy support and invertibility. It does not supply a continuous bridge solver. |
