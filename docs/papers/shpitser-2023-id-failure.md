# Shpitser (2023), hedges for the exact query

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

Figure 1(b–c) distinguishes the effect of setting both `A₁,A₂` on `Y`
from the effect of setting only `A₂`. The latter has a hedge. The
former has an identifying formula. Proposition 1 replaces the earlier
arbitrary-subquery hedge condition by a criterion for the query itself.
For outcome set $Y$ and action set $A$, ID fails exactly when there
are nested $R$-rooted C-forests $F \subsetneq F'$ with $F \cap A = \varnothing$,
$F' \cap A \ne \varnothing$, and every root in $R$ an ancestor of $Y$
in the graph after deleting $A$.

Using the drawing's `W` for the summation variable printed as `C`,
the identifying formula in Figure 1(c) is

$$
P(y\mid\operatorname{do}(a_1,a_2))
= \frac{\sum_w P(y,a_2\mid a_1,w)P(w)}
       {\sum_w P(a_2\mid a_1,w)P(w)}.
$$

[arXiv:2307.03750v1, Figure 1 and Proposition 1](https://arxiv.org/pdf/2307.03750v1)

[Figure1C.lean](../../OpenCausalScience/Papers/Shpitser2023/Figure1C.lean)
uses the parent sets of Figure 1(b) to construct two binary SCMs.
The primitive roots are independent, and allowed arguments can be
inactive. `positive_observational_agreement` checks that all observed
cells agree and are strictly positive. `strict_subquery_disagrees` gives
the probabilities `3/8` and `7/16` for `Y=1` when only `A₂` is
set to zero.

`full_query_formula` proves equality between the paper's observational
ratio and the direct intervention on both treatments at every binary
assignment within each model. `full_query_agrees` verifies that the
intervention agrees across the two models.
`full_query_trace` and `strict_subquery_trace` exercise the Tian–Pearl
graph procedure starting from the factor on `{W,A₂,Y}`. It reaches the
target `{Y}` for the full query. For the subquery with outcome `Y`,
it reaches an ancestor fixed point when identifying the intermediate
factor on `{W,Y}`. This replay concerns the source graph and the two constructed
models. Identification of the full query across all compatible models
uses the paper's argument.

## Fixed points and valid fixing orders

[FixedPointObstruction.lean](../../OpenCausalScience/Papers/Shpitser2023/FixedPointObstruction.lean)
formalizes a graphical step in Proposition 1. If every vertex of a
bidirected-connected set is an ancestor of a retained target within
that set, any fixing order that keeps the target also keeps the entire
set. Each extra vertex has a descendant in the retained target set and in
its current district, even if the current graph still has other vertices.
`proper_fixed_point_blocks_target` proves that such a proper fixed
point makes the target unreachable. The declaration
`Figure1C.strict_subquery_target_not_reachable` applies it to
`{W,Y}` in the paper's four-vertex graph. The general implication from
a hedge to probability-level nonidentifiability is separate.

The [CGA fixture](https://github.com/snu-causality-lab/cga/blob/v0.2.0a1/tests/fixtures/papers/shpitser_2023_figure1c_hedge_counterexample.json)
checks the distinction between the two queries at the identification API.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-19 | [arXiv:2307.03750v1](https://arxiv.org/abs/2307.03750v1) | Figure 1(b–c) and the exact-query distinction. The independent review recorded a positive model pair with subquery responses $67/192$ and $23/64$ and equal full-query responses. | `gpt-6.2-sol` | `ultra` | The record retains those values only. [Lean's separate pair](../../OpenCausalScience/Papers/Shpitser2023/Figure1C.lean) gives $3/8$ and $7/16$. |
| 2027-01-01 | arXiv 2307.03750v1 | Source comparison of Figure 1 and Proposition 1 | `gpt-6.3-astra` | `persistent` | The two-action query is identifiable even though a subquery has a hedge. The replacement tests failure for the requested query. |
