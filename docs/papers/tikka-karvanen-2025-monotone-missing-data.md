# Tikka and Karvanen (2025), monotone missing data

<!-- topic: Missing data -->

[Paper index](../paper-checks.md)

This check uses Theorem 6, Figure 3(b), and Appendix A of *Monotone Missing Data: A Blessing and a Curse*. The arXiv v2 PDF has SHA-256 `6fb1ff34ad24c1f97d43afe5a8453bb454fadef5d5d597697294e63ce0e6d767`. The published TMLR copy has the same path kernels and displayed formula on page 18. [Published copy](https://jyx.jyu.fi/bitstreams/9e980519-1ddc-45e4-9f5c-9664f91b3283/download) · [arXiv:2411.03848v2](https://arxiv.org/pdf/2411.03848v2)

> **Verified discrepancy** · [Appendix A, closed form for a response path](#the-appendix-weight) · The exponent omits the transition to the first missing response.

## Binary witness for any path length

The model is the chain \(X_k^{(1)}\to R_{X_1}\to\cdots\to R_{X_k}\), with \(R=1\) for an observed response. Each response after the first is missing with probability one if its predecessor is missing, and is observed with probability \(1/2\) otherwise. The target proxy records the underlying binary value only if the last response is observed. The two models assign probabilities \(\gamma\) and \(1-\gamma\) to underlying value zero. In either model, the probability of a missing first response given a target value equals that value's marginal probability.

Lean uses the Appendix A pair at \(\gamma=1/4\) and computes both laws directly from the transition probabilities. `path_weights_nonnegative` and `total_tail_one` check nonnegativity and normalization. `observed_laws_equal` checks every cell of the recorded indicators and the target proxy for every finite response word. `target_marginals_differ` gives marginal masses \(1/4\) and \(3/4\) for the underlying target value zero. `no_target_marginal_recovery` proves that a functional of the recorded law cannot recover the marginal in both path models. `figure3b_cells` checks the four-indicator path in Figure 3(b), with positive all-missing and complete-case cells and a structural zero for a response that reappears after going missing. This formalization covers the path model and its target proxy. The paper's embedding into a general missingness DAG and the recovery claims in Theorems 1–5 are separate. [Lean source](../../OpenCausalScience/Papers/TikkaKarvanen2025/SelfCensoring.lean)

## The appendix weight

On page 18, the displayed closed forms for \(f_1\) and \(f_2\) count observed successors in the exponent of \(1/2\). The listed transition kernels contribute a factor of \(1/2\) for each observed predecessor. With \(\gamma=1/4\) and \((X_k^{(1)},R_{X_1},R_{X_2})=(0,1,0)\) on a two-indicator path, the product of the stated kernels is \(3/32\), while the displayed closed form gives \(3/16\). `appendix_first_drop_discrepancy` checks those two numbers. `tail_weight_closed_form` proves the corrected factor \(2^{-\sum_{j=1}^{k-1}r_{X_j}}\) on monotone response patterns and zero on patterns that violate monotonicity. The corrected factor is common to both models, and Lean checks observed-law equality directly from the stated transition kernels. [Source, p. 18](https://arxiv.org/pdf/2411.03848v2#page=18) · [Lean source](../../OpenCausalScience/Papers/TikkaKarvanen2025/SelfCensoring.lean)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | TMLR November 2025 and arXiv 2411.03848v2 | Source comparison of Theorem 6, Figure 3(b) and Appendix A, printed p. 18 | `gpt-6.3-astra` | `persistent` | Both copies use the same displayed exponent. Under the stated transition kernels the first drop also contributes a factor of one half. |
