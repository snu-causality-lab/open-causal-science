# Tian (2008), identifying dynamic sequential plans

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

Theorem 1 in §4 gives a sufficient condition for identifying a plan's
effect in a discrete modular causal Bayesian network. The treatment
kernels are replaced by specified kernels of observed pre-action
variables. In the graph
$G_\sigma$ of the replacement, let $Z_D$ be the covariate ancestors of $Y$.
Identification of $Q[Y\cup Z_D]=P_{x,z\setminus z_D}(y,z_D)$ suffices. This
is the kernel for intervening on all observed vertices outside
$Y\cup Z_D$. Eqs. (15)–(16) combine it with the policy kernels for the
retained treatments. [UAI proceedings](https://proceedings.mlr.press/r6/tian08a.html) ·
[Theorem 1](https://raw.githubusercontent.com/mlresearch/r6/main/assets/tian08a/tian08a.pdf#page=5)

## Theorem 1 for finite kernels

[PolicyReduction.lean](../../OpenCausalScience/Papers/Tian2008/PolicyReduction.lean)
represents the original DAG with explicit latent vertices. A specified
plan replaces the action kernels and their incoming arrows. Its
replacement graph is acyclic, and the policy parents are observed
pre-action variables in $X\cup Z$ as in Assumption 1. The model uses
normalized rational kernels on a common finite alphabet and allows
zero-probability cells.

`Plan.policy_mass_eq_reducedQ` derives Eqs. (15)–(16).
`Plan.retained_parent` establishes closure under parents in the policy
graph. The proof then removes the nonancestors by summing each normalized
sink factor. It factors out the remaining policy product, which reads
only observed coordinates. `Plan.reducedObserved_iff` names the random
coordinates of the resulting atomic kernel as $Y\cup Z_D$, and
`Plan.mem_retainedObservedNonOutcomes` names the outer summation
coordinates as $X_D\cup Z_D$.
[Assumption 1 and Eq. (13)](https://raw.githubusercontent.com/mlresearch/r6/main/assets/tian08a/tian08a.pdf#page=4) ·
[Theorem 1 and Eqs. (15)–(16)](https://raw.githubusercontent.com/mlresearch/r6/main/assets/tian08a/tian08a.pdf#page=5)

`Plan.identified_policy_of_identified_reducedQ` proves sufficiency.
If two models with the same observed law also have the same reduced
atomic kernel, the fixed policy induces the same outcome law in both.
An identification procedure for the reduced atomic kernel supplies
the premise.

## Figure 3 and the finite policy formula

In [Figure3.lean](../../OpenCausalScience/Papers/Tian2008/Figure3.lean),
`policy_mutilation_edges` checks the removal of incoming arrowheads at the
three actions and the addition of the policy parent arrows $Z_i\to X_i$.
This removes the arrow $X_2\to X_3$ and both bidirected edges in the
observed projection. `retained_ancestors` computes $X_D=\{X_1,X_3\}$ and
$Z_D=\{Z_1,Z_3\}$ using the library's directed-ancestor closure, whose
reachability interpretation is proved in
[IdentifyReachability.lean](../../OpenCausalScience/Papers/TianPearl2003/IdentifyReachability.lean).
`reduced_kernel_variables` records the resulting atomic kernel scope
$\{Y,Z_1,Z_3\}$. [UAI 2008, Figure 3](https://raw.githubusercontent.com/mlresearch/r6/main/assets/tian08a/tian08a.pdf#page=7)

In [PolicyFormula.lean](../../OpenCausalScience/Papers/Tian2008/PolicyFormula.lean),
`policy_mass_eq` proves the Figure 3 reduction for arbitrary finite state
lists, deterministic policies $g_1,g_3$, and a normalized middle policy
kernel of $Z_2$. Normalization sums out the $X_2$ policy, $Z_2$ and $U_1$.
`policy_mass_eq_observational_formula` gives the Eq. (41) expression
when the observed event $X_1=g_1(z_1),X_3=g_3(z_3),Z_3=z_3$ has positive
probability at each pair in the sum. It represents the observed joint cell
$P(y,x_1,x_3,z_3)$ as the product of the outcome mechanism and a context
factor independent of the outcome value. Normalization recovers the
mechanism as the observed conditional. This proof uses the explicit
Figure 3 factorization. [UAI 2008, Eqs. (37)–(41)](https://raw.githubusercontent.com/mlresearch/r6/main/assets/tian08a/tian08a.pdf#page=7)

## Binary model pair

The executable fixture uses two binary models of Figure 3(a), with
independent fair latent roots $U_1,U_2$. Only the mechanism for $Z_2$
differs between the models. `observed_cells_agree`,
`observed_cells_positive` and `observed_mass_one` check that their 128
observed cells have identical probabilities, all strictly positive, and
total mass one.

- `policy_value_eq_equation41` compares direct kernel replacement with
  the observational expression. The outcome probability $P^\sigma(Y=1)$
  is $9/20$ under the three identity policies, and stays $9/20$ when the
  middle action instead uses $1-Z_2$.
- `atomic_joint_nonidentification` checks that the observed laws agree
  while $P_{1,0,1}(Y=Z_1=Z_2=Z_3=1)$ is $3/80$ in the first model and
  $1/16$ in the second. `atomic_conditional_eq_observed` proves equality
  of the causal and observed conditionals in Eq. (43). The corresponding
  covariate cell of Eq. (44) has masses $3/64$ and $5/64$.
  [UAI 2008, Eqs. (42)–(44)](https://raw.githubusercontent.com/mlresearch/r6/main/assets/tian08a/tian08a.pdf#page=8)

The [CGA replay](../cga.md#compare-dynamic-policies-and-transport) uses the
same observed tables, policy values, and atomic joint cells.
