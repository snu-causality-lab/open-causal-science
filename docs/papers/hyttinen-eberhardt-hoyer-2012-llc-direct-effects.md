# Hyttinen, Eberhardt and Hoyer (2012), LLC direct effects

<!-- topic: Experimental design -->

[Paper index](../paper-checks.md)

*Learning Linear Cyclic Causal Models with Latent Variables*, JMLR 13 (2012), derives the LLC linear equations for structural coefficients from target-to-passive experimental effects. The statistical interpretation assumes a weakly stable canonical linear model and interventions independent of the disturbances. Every modeled variable is measured in each canonical experiment. [Published paper, §4.1](https://jmlr.org/papers/volume13/hyttinen12a/hyttinen12a.pdf#page=19)

## Rational feedback example

Eq. (16) sums over the passive variables other than the outcome, $\mathcal{U}_k \setminus \{x_u\}$. The condition inside each experimental effect is the target set $\mathcal{J}_k$. This agrees with the examples in Eqs. (19)–(22). [Eq. (16)](https://jmlr.org/papers/volume13/hyttinen12a/hyttinen12a.pdf#page=19) · [Eqs. (19)–(22)](https://jmlr.org/papers/volume13/hyttinen12a/hyttinen12a.pdf#page=20)

In the [finite example](../../OpenCausalScience/Papers/HyttinenEtAl2012/DirectEffects.lean), the three experiments intervene on A, B and C separately. Intervening on A gives effects $1/2$ on B and $21/40$ on C. Intervening on B gives $1/3$ on A and $23/60$ on C. Intervening on C gives zero on both A and B. The direct coefficients into C are $2/5$ from A and $1/4$ from B. Each follows by solving the two coupled equations for the effects into C.

`solution_values` and `solution_satisfies` compute the rational solution and check its six equations. `direct_coefficients_unique` proves that every rational assignment satisfying those equations equals the computed coefficients. The [shared replay](../../replay/PathQueriesAndLLC.lean) exports the given effects and computed coefficients. General rank and stability criteria, disturbance covariance recovery, and sampling error are open in this companion.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | JMLR 13 (2012) | Source comparison of §4.1, LLC equations | `gpt-6.3-astra` | `persistent` | The equations use effects from intervention targets to passive variables. The rational feedback example has a specified intervention pattern. |
