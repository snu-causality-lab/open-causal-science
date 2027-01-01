# Mokhtarian et al. (2022), identification with control-variable CSI

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

> **Verified counterexample** · [Theorem 1, necessity](#when-one-context-graph-is-insufficient) · Independent roots and a shared outcome mechanism let one context identify the overall effect when a different context graph alone cannot.

## The root-control mixture

Theorem 1 combines context-specific effects using the observational
distribution of the root controls. In
[RootControls.lean](../../OpenCausalScience/Papers/MokhtarianEtAl2022/RootControls.lean),
`sufficient_of_context_functions` proves this step of Eq. (3) for the
finite rational kernel model with one control and one latent root. The
premises give each context's effect and the common root weights. The Lean
result checks the aggregation in this model. The general reduction from
an arbitrary label set to separate context graphs is a further proof
obligation.
[AISTATS 2022 proceedings, Theorem 1](https://proceedings.mlr.press/v151/mokhtarian22a/mokhtarian22a.pdf#page=5)

## When one context graph is insufficient

Take the binary observed root $C$, a latent root $U$, and edges
$C\to X$, $U\to X$, $U\to Y$, and $X\to Y$. The only label is $U\to X$ at
$C=0$. The treatment has a control parent, which gives regularity, and
distinct control values have distinct restrictions to that parent, so
Corollary 1 adds no labels. The label set is therefore maximal-regular under
Definitions 5 and 6. Definition 2's structural compatibility makes the
treatment mechanism independent of $U$ at $C=0$, and the outcome has
parents $X,U$ in both strata.
[AISTATS 2022 proceedings, Definitions 2–6 (PDF pp. 4–5)](https://proceedings.mlr.press/v151/mokhtarian22a/mokhtarian22a.pdf#page=4)

Because $C,U$ are independent roots, the outcome distribution under
$\mathrm{do}(X=x)$ has the same $U$-weighted sum at both values of $C$.
At $C=0$, the treatment probability is constant over $U$. For every
compatible full labelled model with positive observational cells,
the cancellation gives

$$
P(Y=y\mid\mathrm{do}(X=x)) = P(Y=y\mid X=x,C=0).
$$

The ratio on the right is continuous wherever the denominator is
positive, as required by the paper. `effect_from_context_zero` checks the
calculation with finite rational kernels, and
`same_context_zero_cells_eq_effect` proves the corresponding agreement
between models. Equality of the positive observed joint gives equality
of the required conditional context cells. The same cancellation gives
the displayed formula for real-valued probabilities.

At $C=1$ the reduced graph has edges $U\to X$, $U\to Y$, and $X\to Y$. The
Lean declaration `context_one_nonidentification` checks two normalized
positive binary kernels that agree on all $P(X,Y\mid C=1)$ cells and give
different $P(Y=1\mid\mathrm{do}(X=1),C=1)$, respectively $7/16$ and
$23/48$. Rational kernel rows can be realized with independent finite
uniform noises by choosing a common denominator for the rows of each
mechanism. These two kernels witness nonidentification for the reduced
$C=1$ graph under Definition 1. The formula above identifies the effect
from the full labelled graph under Definition 4.

Equation (9) of the necessity proof bounds the distance between two observed
laws as the mass on the other strata vanishes. In this example the common
limit has $P(C=0)=0$, where the identifying ratio is undefined. The bound
therefore cannot use continuity on the strictly positive domain to make
the two recovered effects approach each other. Algorithm 1's separate
identification checks still give a sufficient condition in Theorem 1's
setting. Its lines 12–13 can return non-identifiable on this identifiable
labelled graph.
[AISTATS 2022 proceedings, Eqs. (9) and (12), Algorithm 1](https://proceedings.mlr.press/v151/mokhtarian22a/mokhtarian22a.pdf#page=6)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | AISTATS 2022, PMLR 151 | Source comparison of Theorem 1, Eqs. (9), (12) and Algorithm 1 | `gpt-6.3-astra` | `persistent` | Context-wise recovery suffices. The necessity objection uses a mechanism shared between contexts and does not invalidate the mixture step. |
