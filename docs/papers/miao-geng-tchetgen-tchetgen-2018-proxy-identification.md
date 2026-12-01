# Miao, Geng and Tchetgen Tchetgen (2018), identification with confounder proxies

<!-- topic: Identification -->

*Identifying causal effects with proxy variables of an unmeasured confounder*, Biometrika 105(4), 987–993. The check covers the categorical-confounder result in Section 2, Equations (1), (2) and (5). [Journal article](https://doi.org/10.1093/biomet/asy038) · [Author manuscript, arXiv v4](https://arxiv.org/pdf/1609.08816v4#page=3)

## Equal finite proxy and confounder supports

Let `X` be treatment, `Y` outcome, `U` an unobserved confounder, and `Z, W` the proxies. For a fixed treatment level `x` with positive `P(Z=z, X=x)` in each conditioning cell, the paper assumes equal support sizes for `W`, `Z` and `U`, together with `W ⟂ (Z,X) | U`, `Z ⟂ Y | (U,X)` and invertibility of `P(W | Z,x)`. When the causal model gives `P(y | do(x)) = ∑ᵤ P(y | u,x)P(u)`, Equation (5) recovers that probability as `P(y | Z,x) P(W | Z,x)⁻¹ P(W)`. Its three factors use the observed law. [Section 2](https://arxiv.org/pdf/1609.08816v4#page=3)

`proxy_conditional_factorization` and `outcome_conditional_factorization` derive the two conditional matrix products by summing latent cells and dividing by the positive observed conditioning masses. `interventional_mass_eq_observed` then uses the determinant of the observed proxy matrix to justify the cancellation in Equation (5). `same_observed_eq_interventional_mass` proves that two latent models with equal observed margins give the same answer. [Lean proof](../../analysis/OpenCausalScienceAnalysis/Identification/FiniteProxyIdentification.lean)

The model uses finite rational probability tables and represents the two conditional independences by their marginal kernel factorizations. The target is the latent-standardization sum supplied by the causal model. The verification covers the square matrix case in Section 2. [Lean definitions](../../analysis/OpenCausalScienceAnalysis/Identification/FiniteProxyIdentification.lean)

## A binary example

In `BinaryIllustration`, treatment and each proxy match the uniform binary confounder with probability `3/4`. The binary outcome risk depends on both treatment and the confounder. `proxy_determinant` checks that the observed determinant is `1/5` in both treatment arms. `recovered_outcome_masses` applies Equation (5) to recover risks of `3/10` and `7/10`. [Lean verification](../../analysis/OpenCausalScienceAnalysis/Identification/FiniteProxyIdentification.lean)
