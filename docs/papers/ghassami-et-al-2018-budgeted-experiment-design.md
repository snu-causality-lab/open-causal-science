# Ghassami, Salehkaleybar, Kiyavash and Bareinboim (2018), budgeted experiment design

<!-- topic: Experimental design -->

[Paper index](../paper-checks.md)

> **Verified discrepancy** · [Lemma 1, inequality direction](#the-printed-inequality) · The main text reverses the inequality. Supplementary Appendix B proves the increasing direction.

The paper assumes an observational Markov equivalence class is known
and chooses a set of separate single-vertex experiments. Equation (1)
averages the number of newly oriented edges over the DAGs in the
observational class. [ICML proceedings, pp. 1724–1733](https://proceedings.mlr.press/v80/ghassami18a.html)

## The printed inequality

For `I₁ ⊆ I₂`, the main text prints `D(I₂) ≤ D(I₁)` while
describing the objective as increasing. The authors' supplementary
proof establishes `D(I₁) ≤ D(I₂)`. A graph consisting of one undirected
observational edge has two candidate orientations. An empty design
resolves zero edges. Randomizing either endpoint in its own experiment
resolves one edge for either true orientation.
[Main paper, Lemma 1](https://proceedings.mlr.press/v80/ghassami18a/ghassami18a.pdf#page=4) ·
[Supplementary Appendix B](https://proceedings.mlr.press/v80/ghassami18a/ghassami18a-supp.pdf)

## Direction counts from compatible DAGs

[BudgetedOrientation.lean](../../OpenCausalScience/Papers/GhassamiEtAl2018/BudgetedOrientation.lean)
uses the [cut-signature criterion](hauser-buhlmann-2012-interventional-equivalence.md)
to retain candidate DAGs. A true arrow counts when another
observationally equivalent DAG can reverse it and every DAG compatible
with the selected regimes agrees on its direction. Adding experiments
can only remove candidates, so `newly_determined_mono` proves inclusion
of the resolved arrows. `direction_count_mono` proves the inequality
for a fixed true DAG. `direction_count_sum_mono` proves it for the
sum with the same candidate class and hence the same denominator.

`one_edge_class_complete` proves that the single-edge example
has exactly the two displayed candidate edge functions.
`one_edge_direction_counts` checks the sum before and after adding the
experiment, which gives means 0 and 1 over the two true DAGs.
`printed_inequality_fails` records the resulting counterexample.

## Singleton union and diminishing returns

Lemma 2 states that the extra orientations found with the singleton
experiments indexed by $I_1 \cup I_2$ equal the union of orientations found
with those indexed by $I_1$ and those indexed by $I_2$. Each selected
vertex is randomized in its own experiment, with an observational regime.
[Eq. (1), §2](https://proceedings.mlr.press/v80/ghassami18a/ghassami18a.pdf#page=3) ·
[Lemma 2 and Theorem 1, §3](https://proceedings.mlr.press/v80/ghassami18a/ghassami18a.pdf#page=4) ·
[Supplementary Appendix C](https://proceedings.mlr.press/v80/ghassami18a/ghassami18a-supp.pdf#page=1)

[SingletonCoverage.lean](../../OpenCausalScience/Papers/GhassamiEtAl2018/SingletonCoverage.lean)
expresses this union pointwise as a Boolean disjunction. Monotonicity
proves that every edge resolved by either list is resolved by the union
(`resolved_union_included`). Given the full identity, `direction_count_diminishing_returns_of_union`
proves diminishing returns for one true DAG.
`direction_count_sum_diminishing_returns_of_union` sums the inequalities over
the class. Equation (1)'s common positive denominator gives the corresponding
inequality for the uniform mean on a nonempty observational class.

For the path 0 — 1 — 2, the three possible true DAGs orient the edges away
from roots 0, 1, and 2. `path_union` verifies the identity for all 64 ordered
pairs of target sets, each true DAG, and each ordered vertex pair using
the exact cut-signature count. The singleton scores by true root are
`[2,1,1]`, `[2,2,2]`, and `[1,1,2]` when targeting 0, 1, and 2,
respectively. The uniform means are $4/3, 2, 4/3$; the empty design
scores 0 and every pair of targets scores 2. `path_numerators` checks
every numerator with denominator 3. `path_diminishing_returns` checks
the marginal inequality for all nested target sets and additional vertices.
[Replay](../../replay/BudgetedSingletonCoverage.lean) ·
[Machine-readable results](../../replay/fixtures/budgeted-singleton-coverage.json)

The reverse inclusion in Lemma 2 for general graphs and equality with the
paper's Meek closure remain open. The Lean implication from the union identity to
submodularity does not depend on a Meek implementation.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | ICML 2018, PMLR 80 and supplement | Source comparison of Lemma 1 and Appendix B | `gpt-6.3-astra` | `persistent` | The displayed main-text inequality reverses the monotonicity direction used by the proof. |
