# Tian (2008), identifying dynamic sequential plans

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

Let $X_D$ and $Z_D$ be the treatments and covariates ancestral to $Y$ in
the policy graph $G_\sigma$. By Theorem 1 (§4), identifying
$Q[Y\cup Z_D]=P_{x,z\setminus z_D}(y,z_D)$ suffices to identify the policy effect.
This atomic kernel fixes all observed vertices outside $Y\cup Z_D$.
[UAI proceedings](https://proceedings.mlr.press/r6/tian08a.html) ·
[Theorem 1 and Eqs. (15)–(16)](https://raw.githubusercontent.com/mlresearch/r6/main/assets/tian08a/tian08a.pdf#page=5)

## Theorem 1 for finite kernels

[PolicyReduction.lean](../../OpenCausalScience/Papers/Tian2008/PolicyReduction.lean)
represents a modular causal Bayesian network by a DAG with explicit
latent vertices and normalized rational kernels on a common finite
alphabet. A plan replaces the action kernels and their incoming arrows,
using observed pre-action parents from $X\cup Z$ and an acyclic
replacement graph. The reduction allows zero-probability cells.
[Assumption 1 and Eq. (13)](https://raw.githubusercontent.com/mlresearch/r6/main/assets/tian08a/tian08a.pdf#page=4)

`Plan.policy_mass_eq_reducedQ` derives Eqs. (15)–(16) by summing out
nonancestors as normalized sinks and factoring out the observed policy
kernels for $X_D$. `Plan.reducedObserved_iff` locates the random
coordinates $Y\cup Z_D$ and `Plan.mem_retainedObservedNonOutcomes` the
outer sum over $X_D\cup Z_D$.
`Plan.identified_policy_of_identified_reducedQ` proves that agreement on
the reduced kernel between models with the same observed law gives
agreement on the policy effect. Reduced-kernel identification is a
separate premise.

## Figure 3 and the finite policy formula

In [Figure3.lean](../../OpenCausalScience/Papers/Tian2008/Figure3.lean),
`policy_mutilation_edges` checks that inserting the policy arrows
$Z_i\to X_i$ after cutting incoming edges removes $X_2\to X_3$ and both
bidirected edges from the observed projection. `retained_ancestors` uses
directed closure to obtain $X_D=\{X_1,X_3\}$ and $Z_D=\{Z_1,Z_3\}$, leaving
$Q[\{Y,Z_1,Z_3\}]$.
[Figure 3](https://raw.githubusercontent.com/mlresearch/r6/main/assets/tian08a/tian08a.pdf#page=7) ·
[Directed closure](../../OpenCausalScience/Papers/TianPearl2003/IdentifyReachability.lean)

[PolicyFormula.lean](../../OpenCausalScience/Papers/Tian2008/PolicyFormula.lean)
proves Eq. (41) for the Figure 3 factorization, arbitrary finite state
lists, deterministic $g_1,g_3$, and a normalized $X_2$ policy kernel of
$Z_2$. Summing out $X_2,Z_2,U_1$ removes the middle policy from the
formula. `policy_mass_eq_observational_formula` recovers the outcome
mechanism as an observed conditional by canceling the context factor
in $P(y,x_1,x_3,z_3)$. It requires positive mass for
$X_1=g_1(z_1),X_3=g_3(z_3),Z_3=z_3$ at each pair in the sum.
[Eqs. (37)–(41)](https://raw.githubusercontent.com/mlresearch/r6/main/assets/tian08a/tian08a.pdf#page=7)

## Binary model pair

The binary models have independent fair latent roots $U_1,U_2$ and
differ only in the $Z_2$ kernel. Lean checks equality and strict
positivity of all 128 observed cells, with total mass one.

- `policy_value_eq_equation41` checks that direct kernel replacement and
  Eq. (41) both give $P^\sigma(Y=1)=9/20$ when $g_1,g_3$ are the identity
  and the middle action is either $Z_2$ or $1-Z_2$.
- `atomic_joint_nonidentification` checks that the observed laws agree
  while $P_{1,0,1}(Y=Z_1=Z_2=Z_3=1)$ is $3/80$ in the first model and
  $1/16$ in the second. `atomic_conditional_eq_observed` proves equality
  of the causal and observed conditionals in Eq. (43). The corresponding
  covariate cell of Eq. (44) has masses $3/64$ and $5/64$.
  [UAI 2008, Eqs. (42)–(44)](https://raw.githubusercontent.com/mlresearch/r6/main/assets/tian08a/tian08a.pdf#page=8)

[Lean replay and JSON fixture](../cga.md#compare-dynamic-policies-and-transport)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | UAI 2008, PMLR R6 | Source comparison of Assumption 1, Theorem 1 and Eqs. (15)–(16) | `gpt-6.3-astra` | `persistent` | The atomic kernel on the policy ancestors and outcomes suffices for identification. The statement is directional. |
