# Jaber et al. (2022), marginal and conditional identification in a PAG

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

Example 3 of the May 2022 report R-86 illustrates Proposition 2 and
Algorithm 1 on Figure 3(a). It first removes the bucket
`{X₁,W}`, then removes `{X₂}`. The source simplifies the
result to `P(a)P(y,z | w,a)`. [R-86, Section 4.1](https://causalai.net/r86.pdf#page=6)

[Example3.lean](../../OpenCausalScience/Papers/JaberEtAl2022/Example3.lean)
computes possible descendants and possible c-component membership from the
figure's endpoint marks and visibility labels. The first bucket's
possible c-component contains `A,X₁,X₂,W`, and its possible
descendants are `X₁,W,Z,Y`. Their intersection is the bucket. After
removing it, `X₂` is isolated. Lean checks both instances of the
graphical test and obtains the denominator conditioning sets
`{A,X₂}` and `{A,Z,Y}`.

## Proposition 2's bucket quotient

[BucketQuotient.lean](../../OpenCausalScience/Papers/JaberEtAl2022/BucketQuotient.lean)
proves the probability calculation in Proposition 2, Equation (1).
The old kernel is a product of a normalized bucket mechanism and the
retained kernel indexed by the bucket intervention. The conditioning
variables have the same marginal for every such intervention.
`bucket_conditional_eq_mechanism` computes the mechanism by
marginalizing and normalizing the old table.
`bucket_quotient_recovers_kernel` divides it out on supported cells and
recovers the retained kernel at the chosen intervention. The proof that
the PAG condition implies these premises, and the general correctness and
completeness of Algorithm 1, remain separate. [R-86, Appendix D](https://causalai.net/r86.pdf#page=21)

The [CGA marginal IDP contract](https://github.com/snu-causality-lab/cga/blob/v0.2.0a1/docs/reference/PUBLISHED_IDENTIFICATION.md#equivalence-classes)
uses the possible-descendant test of this edition.

## Rule 2 exchanges and normalization in CIDP

CIDP uses Rule 2 in both directions. Line 5 moves actions into the evidence,
line 9 moves evidence into the actions, and lines 10–11 identify and
normalize the reduced joint. The locators use the 35-page May 2022 report
R-86. [R-86, Theorem 1](https://causalai.net/r86.pdf#page=5) ·
[Algorithm 2](https://causalai.net/r86.pdf#page=8)

[CidpExchange.lean](../../OpenCausalScience/Papers/JaberEtAl2022/CidpExchange.lean)
uses a finite binary structural model over a DAG. Each mechanism sees
only its parents' values, and one exogenous distribution is shared by all
mechanisms, so latent confounding is allowed. `SCM.values_set_natural` proves that
setting a free vertex to its natural value changes no value.
`SCM.rule_two_exchange` builds the [Rule 2 response model](pearl-1995-do-calculus.md)
from the natural value of the exchanged vertex and the responses after
setting it. Positive observational mass of the cell gives positive
evidence mass after the intervention (`SCM.regime_positive_of_natural`).
The cellwise independence of the response model then gives equality of
the two conditionals. Rewriting the action form into the observation
form is line 5, and the converse rewriting is line 9.
`normalize_kernel_product` verifies line 11 when the identified joint is a
kernel that sums to one over the outcome times a nonzero factor free of
the outcome. `exchanges_then_normalize` composes a line 5 exchange, a
line 9 exchange and line 11, with one positivity premise on the
observational cell. The independences and the identified
joint are premises. The step from m-separation in the manipulated PAG to
these independences is the content of Theorem 1 and is not formalized.

[PagCalculus.lean](../../OpenCausalScience/Papers/JaberEtAl2022/PagCalculus.lean)
extends the endpoint marks of `Example3` to the operations of Algorithm 2.
It provides upper and lower manipulations, induced subgraphs, directed
ancestors, possible ancestors and descendants, circle buckets,
pc-components and Proposition 2's test. The lower manipulation deletes
the visible edges out of the set and turns the invisible ones into
bidirected edges. `connects` searches the proper simple paths for a
definite m-connecting path in the sense of Definition 3. Each interior
vertex is a definite non-collider outside the conditioning set or a
collider that is an ancestor of a member of it. `ruleTwoApplies` is Rule 2's
separation test. Visibility labels come from the drawing and are kept in
manipulated and induced subgraphs.
[R-86, Definitions 3 and 5 and Proposition 2](https://causalai.net/r86.pdf#page=5)

## Example 4 on Figure 5

[Figure5.lean](../../OpenCausalScience/Papers/JaberEtAl2022/Figure5.lean)
encodes Figure 5(a). As drawn, `E → Y` and `F → Y` are visible, and
`B → Y` is invisible. In Figure 5(c) the label near `E → Y` disappears
together with that edge. `visibility_labels` checks these labels against
Zhang's graphical condition. The edges `G ◦→ E` and `G ◦→ F` come from a
vertex that is not adjacent to `Y`, and no edge is into `B`. The query is
`P_{a,f}(y | b, e)`.
[R-86, Example 4 and Figure 5](https://causalai.net/r86.pdf#page=9)
· [NeurIPS version, Example 4](https://proceedings.neurips.cc/paper_files/paper/2022/file/17a9ab4190289f0e1504bbb98d1d111a-Paper-Conference.pdf#page=9)

- `phase_one`: `D = PossAn({Y, B, E})` in the graph without `A` and `F` is
  `{B, C, E, G, Y}`. The bucket `{A, B}` meets `D` and is not contained in
  it, and Rule 2 moves `A` into the evidence. After the update, no bucket
  meets `D` without being contained in it.
- `phase_two`: Rule 2 moves `E` into the actions. The test for `{A, B}`
  fails, both before and after that move.
- `phase_two_blocking_edge`: in `P_{\overline{E,F}\,\underline{A,B}}`,
  the invisible edge `B → Y` has become `B ↔ Y`, and a definite
  m-connecting path joins `B` and `Y` given `{E, F}`. The upper
  manipulation deletes `B ◦→ E`. The May report names `B ↔ E` in a
  manipulation that omits `F`. The NeurIPS version already uses `B ↔ Y`
  and the current action set. Before `E` is moved, `B ◦→ E` is kept
  because the mark at `B` is a circle.
- `phase_three`: Algorithm 1 for `P_{e,f}(y, a, b)` has `D = {A, B, Y}`.
  Initially only the bucket `{E}` passes Proposition 2's test. `C`, `F`
  and `G` fail it. Removing `E`, `F`, `C` and `G` in turn reaches `D`.
- `phase_three_denominators`: the four quotients condition on
  `{A, B, C, F, G}`, `{A, B, C, G}`, `{A, B, G, Y}` and `{A, B, Y}`.

`example4_conditional_effect` proves the returned formula
`P_{a,f}(y | b, e) = P(y | b, e, f)` in every finite structural model that
satisfies three premises: the two cellwise Rule 2 independences, positive
observational mass of the cell `(f, a, e, b)`, and the source's
simplified output `P_{e,f}(y, a, b) = P(y | b, e, f) P(a, b)` for both
outcome values. The theorem derives the positivity of the intermediate
conditioning cells. The graph traces above are checked on the figure. The
simplified IDP output is a premise.

## Figure 4(b–c) and the exact reduced joint

[Figure4C.lean](../../OpenCausalScience/Papers/JaberEtAl2022/Figure4C.lean)
runs CIDP for `P_x(y | z)` on the PAG `P₂` of Figure 4(b).
`cidp_fails_at_line_seven` checks that `D = {W, T, Z, Y}` and that the
bucket `{X, Z}` meets it without being contained in it. No edge is out of
`X`, so the lower manipulation leaves `P₂` unchanged. The path
`X ←◦ W → Y` is definite m-connecting given `Z`, so Rule 2 fails and CIDP
returns FAIL at line 7. [R-86, Observation 3 and Figure 4](https://causalai.net/r86.pdf#page=8)

The source then cites the causal diagram `G` of Figure 4(c), which it
places in the class of `P₂`. Lean takes that membership from the source.
`rule_two_blocked` exhibits the walk `Z ← W → Y`, open given `X`, in `G`
with the edges into `X` and out of `Z` deleted. IDC therefore reduces
`P_x(y | z)` to the exact joint `P_x(y, z)`. `reduced_joint_trace` checks
that every vertex is an ancestor of `{Y, Z}` and that removing `X` leaves
singleton c-components. Tian's recursion for the factor on `Z` reaches
the ancestor fixed point `{X, Z}`. `hedge_for_reduced_joint` checks the
conditions of a hedge formed by `{X, Z}` and `{Z}` with root set `{Z}`.

The module also gives a direct two-model witness under allowed-parent
semantics: each equation may ignore some inputs of `G`. Both models have
a fair `W`, an unused fair `T`, a
fair latent shared by `X` and `Z`, and private noises of `Z` and `Y` that
take the value 1 with probability `1/4`. `X` copies the shared latent and
`Y` reads `W`. `Z` reads the shared latent and `W` in the first model, and
`X` and `W` in the second. `positive_observational_agreement` checks
equal and strictly positive observational distributions.
`reduced_joint_disagrees` gives `P_{x=0}(Y=1, Z=0) = 1/4` and `3/16`, and
`conditional_effect_disagrees` gives `P_{x=0}(Y=1 | Z=0) = 1/2` and `3/8`.
The source cites Shpitser and Pearl (2006), Corollary 2, for this
nonidentification. The [IDC record](shpitser-pearl-2006-conditional-idc.md#later-hedge-criterion)
notes that this corollary inherits the arbitrary-subquery hedge condition.
These models witness disagreement on the exact query independently of
that condition. Formalizing two models that realize every edge of `G`
and proving that `G` belongs to the class represented by `P₂` remain open.
The [exact-query hedge record](shpitser-2023-id-failure.md) gives the
corrected criterion for joint ID.

## What remains open for CIDP

The checks cover the Rule 2 and normalization algebra and the two
figures. Several general steps remain open:

- Theorem 1's soundness, from separation in the manipulated PAG to the
  cellwise independences in every represented model;
- the soundness of Algorithm 1 for the reduced joint, beyond the bucket
  quotient above;
- the general soundness and the completeness of Algorithm 2 (Theorem 4).

Appendix E's Propositions 6–7 invoke the conditional hedge criterion in
R-86 Theorem 5, which allows strict subqueries. These checks do not
use that criterion to decide any failure. [R-86, Appendix E](https://causalai.net/r86.pdf#page=23)
