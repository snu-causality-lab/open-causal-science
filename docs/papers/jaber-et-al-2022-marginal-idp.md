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
[R-86, Definition 3](https://causalai.net/r86.pdf#page=5) · [Definition 5 and Proposition 2](https://causalai.net/r86.pdf#page=6)

## Author implementation and finite comparison

The author-maintained PAGId package follows both bucket-exchange phases
and normalizes the joint returned by marginal IDP. Its `Rule2` applies
the upper manipulation first. Its lower manipulation calls `pcalg`
to assess visibility on that intermediate graph and deletes visible
outgoing arrows. It leaves the invisible directed edges in place.
The R-86 test used here and in CGA keeps the original PAG's visibility
labels and turns invisible outgoing arrows into bidirected edges.
The source implementations therefore use different marked graphs.
[PAGId, CIDP](https://github.com/adele/PAGId/blob/9e81dc214dcad8cc2629ac9212b92f907f6247a0/R/CIDP.R#L59-L112) · [PAGId, Rule 2 and graph surgery](https://github.com/adele/PAGId/blob/9e81dc214dcad8cc2629ac9212b92f907f6247a0/R/PAGCalculus.R#L35-L91) · [R-86, §2](https://causalai.net/r86.pdf#page=3)

On Figure 4(b), the pinned PAGId Rule 2 function returns false and
its path search returns `X,W,Y`. In Figure 5's final exchange test,
the direct connection between `B` and `Y` blocks the exchange in
both marked graphs. The
[Lean fixture](../../replay/fixtures/cidp-figures.json), exported by
`lake env lean replay/CidpFigures.lean`, records the original endpoints,
both directions of successful exchange, and the evidence for each
type of stop.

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

A separate query on the same topology, `P_b(y | c)`, reaches line 10
with both sets unchanged. In `alternate_query_idp_failure_frame`,
the region of `C` in the ancestors of `{C,Y}` leads to a recursive
target `{C,E,F,G}`. After removing `Y`, the kernel vertex set is
`{A,B,C,E,F,G}`. Proposition 2 cannot remove `{A,B}` and every
singleton region in the target is the whole target. This checks the
terminal frame of that marginal call. CGA reports it as an unresolved
conditional query. [R-86, Algorithm 1](https://causalai.net/r86.pdf#page=7) · [Algorithm 2](https://causalai.net/r86.pdf#page=8)

## Figure 4(b–c) and the exact reduced joint

CIDP stops on Figure 4(b). A two-model witness in the diagram of
Figure 4(c) shows disagreement on the queried conditional effect under
allowed-parent semantics, using the source's claim that the diagram is
compatible with the PAG. The general completeness argument is treated
separately in [the Appendix E review](#appendix-e-and-exact-reduced-joints).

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
take the value 1 with probability `1/4`. The five exogenous bits are
mutually independent. Write `H` for the shared
latent and `N_Z,N_Y` for the private bits. Both models have `X = H`
and `Y = W xor N_Y`. The first has `Z = H xor W xor N_Z`, while the second
has `Z = X xor W xor N_Z`. `positive_observational_agreement` checks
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

## Appendix E and exact reduced joints

Proposition 6 treats line 7, when the Rule 2 test for moving a bucket's
treated vertices into the evidence fails. Proposition 7 treats line 10, when
marginal IDP fails after the bucket exchanges. Both invoke R-86 Theorem 5,
which permits a hedge for a strict subquery. [R-86, Theorem 5](https://causalai.net/r86.pdf#page=13) · [Appendix E](https://causalai.net/r86.pdf#page=23)

For the query at either failure point, fix the constructed causal diagram
and let $W\subseteq Z$ be the maximal Rule 2 exchange set in that diagram.
Fixed-graph IDC asks whether the joint with actions $X\cup W$ and targets
$Y\cup(Z\setminus W)$ is identified. The larger forest must meet the
full action set, the smaller forest must avoid it, and each root must
reach the target in the graph induced after deleting the full action set.
Shpitser's Figure 1 shows why a hedge under a subset of the actions does
not suffice. [IDC, Corollary 1 and Theorem 6](https://ftp.cs.ucla.edu/pub/stat_ser/r329-uai.pdf#page=5) · [Exact-query hedge criterion](shpitser-2023-id-failure.md)

### Proposition 6, failure at line 7

In Case (1a), the proper active path has no colliders, so its interior
avoids all of $X\cup Z$. The directed subsequence from Lemma 9 preserves
this avoidance. With the bow from Lemma 10, the two-vertex forest and
its singleton root give a hedge for the exact joint, for every
$W\subseteq Z$. [CidpReducedJoint.lean](../../OpenCausalScience/Papers/JaberEtAl2022/CidpReducedJoint.lean)
proves `root_reaches_reduced_joint`, the directed-suffix calculation
after deleting $X\cup W$. The bow construction and the realization of the
path in a compatible diagram are premises of this application.
[R-86, p. 23](https://causalai.net/r86.pdf#page=23)

The same calculation can use a retained evidence vertex as the endpoint.
In Case (1b), using the first evidence vertex on the collider's activation
path requires showing that this vertex survives the diagram's Rule 2
exchanges. The suffix must be checked in the graph with the incoming
arrows at $X$ and the outgoing arrows at that evidence vertex deleted,
and with the endpoint omitted from the conditioning set.
[R-86, pp. 23–24](https://causalai.net/r86.pdf#page=23)

Case (2a) prints a possible-ancestor condition for $X^*\in X$ in an
induced graph that excludes $X$. In Case (2b) the construction chooses a
vertex $D$ just after the last vertex of the treatment bucket on the
path to $Z^*$. This choice has no value when the path ends in that
bucket. `Figure4C.case_two_b_same_bucket_endpoint` checks the geometry
in Figure 4(b): the failure path enters $X$ and the circle edge
$X\mathbin{\circ-\circ}Z$ reaches the only evidence vertex inside
$\{X,Z\}$. The existing [Figure 4(c) witness](#figure-4bc-and-the-exact-reduced-joint)
handles this concrete case through a compatible diagram supplied by the
source. [R-86, p. 24](https://causalai.net/r86.pdf#page=24)

### Proposition 7, failure at line 10

The bow of Case (1a) has a proper path from $X$ to $Y$ for the sets
$X$ and $Y\cup Z$ in the source’s definition of proper. Its suffix supplies the same exact ancestry as in
Proposition 6, Case (1a). Cases (1b–c) require the chosen evidence
endpoint to remain after the fixed-graph exchanges. Line 8 itself
tests a whole evidence bucket. In Figure 5 the bucket $\{A,B\}$ is
retained while the singleton test for $A$ succeeds given $B$ and the
actions $\{E,F\}$. Lean checks both tests in
`Figure5.retained_bucket_and_exchangeable_member`. Figure 5 succeeds
at line 10 and illustrates only the distinction between the two tests.
[R-86, Figure 5](https://causalai.net/r86.pdf#page=9) · [Proof, pp. 24–25](https://causalai.net/r86.pdf#page=24)

In Cases (2a–c), a P-hedge for the input to marginal IDP precedes the
additional exchanges in the chosen causal diagram. Keeping the selected
root-reachable targets in the reduced joint addresses ancestry when the
realized paths avoid the exchanged vertices. The smaller forest must
also avoid every exchanged vertex, or a replacement forest must be
constructed. Case (2a)'s back-door path argument uses collider
descendants in $Z$. Its separation test conditions on
$X\cup(Z\setminus\{Z'\})$, so a collider that only reaches the omitted
$Z'$ needs another activation argument. The exact-query transfer in
these cases remains open in this review.
[R-86, pp. 25–26](https://causalai.net/r86.pdf#page=25) · [Marginal IDP, ICML 2019](https://proceedings.mlr.press/v97/jaber19a/jaber19a.pdf#page=8)

The Lean checks cover the Rule 2 exchange and normalization algebra,
the two figures, and the surviving suffix. Separation-to-independence
for arbitrary manipulated PAGs, soundness of Algorithm 1 for the
reduced joint, and the general soundness and completeness of Algorithm 2
remain outside these checks.

## Query and compatible diagrams

CGA's `identify_pag_causal_effect(graph, *, outcomes, interventions=())`
takes a no-selection `CausalPAG` and uses the possible-descendant test
of Algorithm 1. An `IdentifiedPAGEffect` carries a symbolic formula
for `P(Y | do(X))` across compatible causal diagrams. The caller supplies
the observational law when evaluating the formula at the requested
treatment and outcome assignments. Each quotient requires support
for its conditioning cell and the computed bucket mechanism.
[CGA marginal IDP contract at `61cc073`](https://github.com/snu-causality-lab/cga/blob/61cc073a94cba296da1a539e0325eec16d5e355c/docs/reference/PUBLISHED_IDENTIFICATION.md#equivalence-classes)

The [ICML 2019 IDP record](jaber-zhang-bareinboim-2019-idp.md)
covers the earlier bucket-removal criterion and its worked expression.
The 2022 report separately treats conditional identification in
§4.2. The Lean results above address the marginal algorithm's
example and the local probability identity. Passing the bucket test
must still be linked to the kernel premises across compatible diagrams,
and the general marginal IDP success and failure arguments remain open.
[R-86, Definition 4 and §4.1](https://causalai.net/r86.pdf#page=6)

The May 2022 R-86 PDF has SHA-256
`768cfc03e8a01abd3c99406f96ab896a7d6b2ea14620cebecebdc3727e777fca`.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-19 | [May 2022 R-86](https://causalai.net/r86.pdf) | Theorem 5, Figures 4–5 and Appendix E Propositions 6–7. Exact reduced-query checks in the shown cases and source comparison of remaining proof branches. | `gpt-6.2-sol` | `ultra` | [Figure 4](#figure-4bc-and-the-exact-reduced-joint) · [Appendix E](#appendix-e-and-exact-reduced-joints) |
| 2027-01-01 | R-86, May 2022 and NeurIPS 2022 | Source comparison of Example 3, Algorithms 1–2 and Appendix E | `gpt-6.3-astra` | `persistent` | The first removal concerns a whole bucket. The conditional normalization and the marginal identification argument have distinct assumptions. |
