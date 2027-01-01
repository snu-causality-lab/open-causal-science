# Correa and Bareinboim (2020), a calculus for stochastic interventions

<!-- topic: Identification -->

[Paper index](../paper-checks.md) · [AAAI proceedings](https://doi.org/10.1609/AAAI.V34I06.6567)

## Rule 2 and Figure 3

Theorem 1, Rule 2, Equation (12) concerns a change of regime at observed
variables $Z$. The two distributions condition on $Z=z,W=w$.
The sufficient graphical condition is $Y \perp Z \mid W$ in **both**
regime graphs after removing directed arrows out of $Z$. This operation
keeps the bidirected edges in each regime graph. The regimes may change
observed and latent inputs to $Z$.

In [RuleTwo.lean](../../OpenCausalScience/Papers/CorreaBareinboim2020StochasticInterventions/RuleTwo.lean),
`rule_two_checks_iff` reflects the two separation queries. Figure 3 gives
two positive checks. For Equation (16), the pair is the target policy
$P^*(X \mid R)$ with idle $Z$ versus the same policy with $do(z)$.
For the first factor of Equation (18), the pair is $do(z)$ versus the
surrogate policy $P^*(Z \mid X)$ with $R,X$ conditioned on. If $X$
is removed from that second conditioning set, the surrogate graph has
the open path $Z \leftarrow X \leftrightarrow Y$ while the atomic graph
still passes.

## Conditional mass identity

`supported_regime_exchange` proves the finite rational identity for a
supported $(z,w)$-cell given the two response-model independence conditions
and equality of the controlled joint and covariate masses. It applies
the supported action/observation exchange in each regime and composes
the two equalities. A shared exogenous law and identical responses
under the controlled setting give the required mass equalities in
`supported_regime_exchange_of_shared_responses`. Deriving the independence
and response hypotheses from an arbitrary compatible SCM remains open.
Rules 1 and 3 and Algorithm 1 remain open as well.

The [Lean replay](../../replay/StochasticMonotoneRules.lean) exports
[the three Figure 3 comparisons](../../replay/fixtures/stochastic-monotone-rules.json).

## Review history

Reviewed proceedings or journal PDF SHA-256 `71606d65651536afe916ca3e980179797d737da4656d96ebd822a6589ebce18a`.

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-18 | [AAAI 2020 proceedings](https://doi.org/10.1609/AAAI.V34I06.6567) | Theorem 1 Rule 2 and Figure 3. Checked both separation tests and the supported finite exchange identity. | `gpt-6.2-sol` | `ultra` | [Rule 2 and Figure 3](#rule-2-and-figure-3) |
| 2027-01-01 | AAAI 2020 | Source comparison of Theorem 1, Rule 2 and Figure 3 | `gpt-6.3-astra` | `persistent` | The regime change keeps the specified observations. The figure comparison does not establish a full search procedure. |
