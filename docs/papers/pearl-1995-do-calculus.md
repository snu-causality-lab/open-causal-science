# Pearl (1995), observation deletion and action–observation exchange

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

## Rule 1 in finite DAGs

Theorem 4.1, Rule 1, Equation (10) removes $Z$ from the observations in
$P(y\mid do(x),z,w)$ when $(Y\perp Z\mid X,W)_{G_{\bar X}}$.
$G_{\bar X}$ removes incoming arrows at the action vertices. The finite
DAG can include latent vertices.
[AISTATS pre-proceedings](https://proceedings.mlr.press/r0/pearl95a.html)

[RuleOneKernels.lean](../../OpenCausalScience/Papers/Pearl1995/RuleOneKernels.lean)
derives the ancestral margin from normalized rational node kernels on
a common finite alphabet. Moral separation splits the conditioned mass
into two sums. `kernelCrossProduct`
proves the independence identity and
`supported_observation_deletion_for_kernels` divides on supported cells.

[InterventionKernels.lean](../../OpenCausalScience/Papers/Pearl1995/InterventionKernels.lean)
inserts point masses at the action vertices and proves that masses of
events on an untouched ancestral set agree before and after intervention.

## Rule 2 and action–observation exchange

Theorem 4.1, Rule 2, Equation (11) equates $P(y\mid do(x),do(z),w)$ and
$P(y\mid do(x),z,w)$ when $(Y\perp Z\mid X,W)_{G_{\bar X,\underline Z}}$.
This graph removes incoming arrows at $X$ and outgoing arrows at $Z$.
[AISTATS pre-proceedings](https://proceedings.mlr.press/r0/pearl95a.html)

[RuleTwo.lean](../../OpenCausalScience/Papers/Pearl1995/RuleTwo.lean)
proves the probability step for a finite response model with a common
exogenous law. The other interventions are already fixed. In the set
regime, the model keeps the natural value of the exchanged variables as a
separate response. Lean derives from the response definitions that, when
the natural value equals the setting, the outcome and covariate events
agree on each unit.
`Model.supported_action_observation_exchange` then proves the equality of
the two conditionals from conditional independence in the set regime and
positive conditioning masses.

The binary example has a common cause `W` of `Z` and `Y` and an
arrow from `Z` to `Y`. Lean checks the independence and support premises
for every conditioning cell. Without conditioning on `W`, the risk
under setting `Z` to zero is `1/2`, and the risk among units with
observed `Z=0` is `1/4`.

## Deriving the independence premise from the cut graph

[RuleTwoGraph.lean](../../OpenCausalScience/Papers/Pearl1995/RuleTwoGraph.lean)
uses a ranked finite binary structural model. Earlier actions are already
applied. The model has independent finite noise laws for a treatment
block, an outcome block, and the observed roots. The observed roots'
values determine the root input, so conditioning on the root input is
conditioning on the observed roots.

`SCM.natural_eq_set` proves that setting a variable to its own natural
value preserves every response. The exchanged variable also keeps its
natural value when its children receive a set value.
`SCM.supported_rule_two_of_separated_skeleton` removes the exchanged
variable's outgoing arrows and the conditioned roots, then uses the
undirected graph of remaining arrows. The two noise blocks follow its
connected components on the exchanged variable's side and the remaining
side. If the outcome lies in the remaining side, the cut makes the
natural exchanged response and the set outcome functions of separate
noise blocks at each conditioned root value. The factorization of the
conditioned masses yields the exchange identity on supported cells.

This graph condition uses separation in the entire remaining skeleton
and conditions only on observed roots. Pearl's theorem allows general
d-separation, including paths blocked by collider structure and
conditioning on nonroots.

## Arbitrary d-separation in a factorized finite cut regime

[RuleTwoMoralization.lean](../../OpenCausalScience/Papers/Pearl1995/RuleTwoMoralization.lean)
starts from an exact factorization of the joint response table on the
cut graph. It uses all ancestors of the natural exchange responses, set
outcomes, and set covariates. A coordinate belongs to a factor if it is the factor's
vertex or a parent of that vertex. The unconditioned coordinates of a
factor form a clique in the ancestral moral graph. Lean places each such
factor on one side of the separation and splits the conditional mass
into two finite sums. The resulting independence identity applies to
joint endpoint readouts and arbitrary conditioning vertices, including
nonroots. The support assumptions enter when the masses are divided.

[AncestralFactorization.lean](../../OpenCausalScience/Papers/Pearl1995/AncestralFactorization.lean)
derives the ancestor-factor table from the full joint table for
normalized binary node kernels. At each elimination step it selects a
highest-ranked remaining nonancestor. The variable is childless in the
remaining graph, so summing its two values removes its normalized
factor and preserves all other factors.
`supported_rule_two_of_factorized_joint` combines this derivation with
ancestral moralization and action–observation exchange. It takes as
input an exact factorized joint tabulation of the responses in the
cut regime, with retained row lists representing the fixed evidence
cell and readouts using only their declared endpoint coordinates.
Deriving that tabulation directly from a general structural causal
model, including the graph construction for earlier and simultaneous
actions, is a separate probability-model step.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | AISTATS 1995, PMLR R0 | Source comparison of Theorem 4.1, Eqs. (10)–(11) | `gpt-6.3-astra` | `persistent` | Observation deletion and action–observation exchange have different cut graphs. Division in the finite result requires supported cells. |
