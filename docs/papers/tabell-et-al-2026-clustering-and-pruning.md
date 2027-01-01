# Tabell, Tikka and Karvanen (2026), clustering and pruning in causal data fusion

<!-- topic: Identification -->

[Paper index](../paper-checks.md) · [JMLR 27(175), published text](https://jmlr.org/papers/v27/25-1140.html)

## Restricting input distributions

Definition 6 restricts a supplied kernel $P(A_i\mid do(B_i),C_i)$ to the retained vertices $W$ when $B_i\cup C_i\subseteq W$ and $A_i\cap W\ne\varnothing$. The resulting kernel has outcomes $A_i\cap W$ and the same action and conditioning variables. This operation marginalizes a single supplied input at a time. [Definition 6](https://www.jmlr.org/papers/volume27/25-1140/25-1140.pdf#page=7)

[SourceKernel.lean](../../OpenCausalScience/Identification/SourceKernel.lean) computes this restriction. `restrict_eq_some_iff` verifies the exact conditions and output. [Pruning.lean](../../OpenCausalScience/Papers/TabellEtAl2026/Pruning.lean) checks the Theorem 7 graph premise that every input action and condition is a proper ancestor of some outcome. The union of proper ancestor sets may contain an outcome when it is an ancestor of another outcome. [Theorem 7](https://www.jmlr.org/papers/volume27/25-1140/25-1140.pdf#page=8)

## Structural equality and Figure 2

`retained_response`, `retained_causal_mass` and `retained_conditional_mass` prove the structural equality for finite binary models on a parent-closed set of observed and latent vertices. The proof evaluates the same equations and unit law in the induced DAG, retaining the intervention values on that set. Retained events may concern only observed vertices. For a conditional interpretation, its denominator must be positive. These equalities and input marginalization give the positive identification transfer. For the converse, [IndependentExtension.lean](../../OpenCausalScience/Papers/TabellEtAl2026/IndependentExtension.lean) constructs the same independent discarded law for both reduced models. `source_conditional_product` proves that each original source conditional is its retained conditional times a common discarded-event probability. For a source with no retained outcomes, use the conditioning event as the retained joint event. This is the binary finite extension construction for graph-compatible mechanisms and supported source cells. The equivalence over the paper's full SCM class, pruning Theorems 8–9 and the clustering criterion remain open.

[Figure2.lean](../../OpenCausalScience/Papers/TabellEtAl2026/Figure2.lean) checks the published Figure 2(a), with $X\to Y, X\to Z, Y\to Z$. Although $Z$ is outside the outcome ancestry, the two separate sources $P(Z)$ and $P(X,Y\mid Z)$ both disappear on direct restriction. On the same graph, an experimental input $P(Y,Z\mid do(X))$ passes the input guard and marginalizes to $P(Y\mid do(X))$.

## Review history

Reviewed proceedings or journal PDF SHA-256 `933201e0ec58009b3d5e891afcdbd69690e770ae7558dec603cbf4fbe627f790`.

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-18 | [JMLR 27(175)](https://jmlr.org/papers/v27/25-1140.html) | Source comparison of Definition 6, Theorem 7 and its Appendix A extension, and Figure 2(a). | `gpt-6.2-sol` | `ultra` | [Structural equality and Figure 2](#structural-equality-and-figure-2) |
| 2027-01-01 | JMLR 27, article 175 (2026) | Source comparison of Definition 6, Theorem 7 and Figure 2 | `gpt-6.3-astra` | `persistent` | The non-ancestor pruning theorem places the supplied intervention and conditioning sets among outcome ancestors. The finite extension uses supported cells. |
