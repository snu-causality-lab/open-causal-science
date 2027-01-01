# Maiti, Plecko and Bareinboim (2025), counterfactual identification under monotonicity

<!-- topic: Counterfactual identification -->

[Paper index](../paper-checks.md) · [AAAI proceedings](https://doi.org/10.1609/AAAI.V39I25.34888)

## Binary monotonicity reduction

Lemma 2 compares two assignments with the same values of the nonmonotone
parents and componentwise ordered values of the positive monotone parents.
Write the two binary responses as $W_\ell \leq W_h$ pointwise. The pair
$(0,0)$ reduces to $W_h=0$, and $(1,1)$ reduces to $W_\ell=1$.
The pair $(1,0)$ is impossible. With an additional counterfactual event
$E$, the remaining pair has mass
$$
P(E,W_\ell=0,W_h=1)
= P(E,W_h=1)-P(E,W_\ell=1)
= P(E,W_\ell=0)-P(E,W_h=0).
$$
These are Equations (11) and (12). $E$ is held fixed in both terms.

In [MonotonicityReduction.lean](../../OpenCausalScience/Papers/MaitiEtAl2025/MonotonicityReduction.lean),
`reduce` returns the signed terms and `reduction_preserves_mass` proves
their equality with the input query for arbitrary finite rational weights
under the pointwise response order. The [Lean replay](../../replay/StochasticMonotoneRules.lean)
exports [all four response pairs with both difference conventions](../../replay/fixtures/stochastic-monotone-rules.json).
The proof uses the ordered-response premise directly. Global monotonicity
from edge signs and the full M-ID and M-REDUCE algorithms remain open.

## Review history

Reviewed proceedings or journal PDF SHA-256 `7ebffb33a418f11b011ed000919930bd18b0f1c2ae323dd07f44f3d13ecd8f1e`.

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-18 | [AAAI 2025 proceedings](https://doi.org/10.1609/AAAI.V39I25.34888) | Lemma 2 for two ordered binary potential responses and the resulting event masses. | `gpt-6.2-sol` | `ultra` | [Binary monotonicity reduction](#binary-monotonicity-reduction) |
| 2027-01-01 | AAAI 2025 and R-116, December 2024 | Source comparison of Lemma 2, monotonicity reduction | `gpt-6.3-astra` | `persistent` | The two responses share all nonmonotone parents and order the positive monotone parents. The reduction uses that pointwise ordering. |
