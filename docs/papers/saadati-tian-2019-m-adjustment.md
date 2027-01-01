# Saadati and Tian (2019), adjustment for causal effects with missing data

<!-- topic: Missing data -->

[Paper index](../paper-checks.md)

> **Verified counterexample** · [Theorem 2, completeness of Algorithm 1](#runs-of-algorithm-1-without-output) · On `X → M → Y` with an isolated indicator for `M`, the empty set satisfies Definition 8, but no run of Algorithm 1 outputs any set.

An m-adjustment set `Z` recovers `P(y | do(x))` by Eq. (2), the sum over `z`
of `P(y | x, z, R_W = 1) P(z | R_W = 1)` with `W = V_m ∩ (X ∪ Y ∪ Z)`. Both
factors are recoverable from data in which the variables of `W` are
observed. The paper writes `R_V = 1` when `V` is observed, unlike
[Tian (2015)](tian-2015-missing-at-random.md). Its m-graphs may contain
bidirected edges, and indicators are never parents of substantive
variables. The Lean statements follow the camera-ready ECML PKDD 2019
version from the second author's site, with the PDF's page numbering.
[Definition 5 and Proposition 1](https://faculty.sites.iastate.edu/jtian/files/inline-files/ecml-19-cmr.pdf#page=7) ·
[Definition 6 and Theorem 1](https://faculty.sites.iastate.edu/jtian/files/inline-files/ecml-19-cmr.pdf#page=8) ·
[Definition 8 and Proposition 2](https://faculty.sites.iastate.edu/jtian/files/inline-files/ecml-19-cmr.pdf#page=10) ·
[Algorithm 1](https://faculty.sites.iastate.edu/jtian/files/inline-files/ecml-19-cmr.pdf#page=11) · [Proposition 3](https://faculty.sites.iastate.edu/jtian/files/inline-files/ecml-19-cmr.pdf#page=10) ·
[Theorem 2](https://faculty.sites.iastate.edu/jtian/files/inline-files/ecml-19-cmr.pdf#page=12)

## The m-adjustment criterion

[Criterion.lean](../../OpenCausalScience/Papers/SaadatiTian2019/Criterion.lean)
states Definition 8 on a mixed graph. `Criterion` requires disjoint `X`,
`Y` and `Z` among the substantive variables and the four printed conditions:
(a) `Z ∩ D_pcp(X, Y) = ∅`, (b) `(Y ⊥ X | Z, R_W)` in the proper back-door
graph, (c) `(Y ⊥ R_W | X)` in `G_{\overline X}` and (d)
`((X ∩ \mathrm{An}(R_W)) ⊥ Y)` in `G_{\underline X}`. Separation means that no
simple active path exists. The proper back-door graph deletes the first
arrow of every proper causal path, as in Definition 7. `G_{\overline X}`
deletes every edge with an arrowhead at `X`, and `G_{\underline X}` deletes
the arrows out of `X`. `InDpcp` transcribes
`D_{pcp}(X, Y) = \mathrm{De}((\mathrm{De}(X)_{G_{\overline X}} \setminus X) ∩ \mathrm{An}(Y)_{G_{\overline X}})`
with the outer descendants taken in `G`. `dpcp_iff` and `criterion_iff`
prove the executable tests correct. The statements need no acyclicity
hypothesis.

Definition 6, the path version, and Proposition 2, its equivalence with
Definition 8, are not formalized. Definition 6(a) takes descendants in
`G_{\overline X}`, while `D_pcp` takes the outer descendants in `G`. Proposition 2
must reconcile the two forms. Definition 6(b) uses the same phrase “all
non-causal paths” whose literal reading fails for joint treatments in
[Correa, Tian and Bareinboim (2018)](correa-tian-bareinboim-2018-selection-adjustment.md#proper-paths-with-joint-treatment).

## Published examples

[Figures.lean](../../OpenCausalScience/Papers/SaadatiTian2019/Figures.lean)
evaluates Definition 8 on the published m-graphs. Candidate sets range over
the substantive variables outside `X ∪ Y`.

* Figure 1(b): the empty set satisfies the graph criterion. The introduction
  uses it to recover the effect as `P(y | do(x)) = P(y | x, R_X = 1)`.
* Figure 1(c): no candidate passes. The paper states the stronger claim that
  the effect is not recoverable by any method, which is not checked here.
* Figure 3: exactly `{V_m1}` and `{V_m1, V_m2}` pass. The second set is
  d-connected to `R_W = {R_1, R_2}`, so it fails condition (c) of
  Proposition 1, as the text says. Equations (3) and (4) are not verified.
* Figure 4 with `k = 1`: a candidate passes exactly when it meets
  `{V_11, V_12, V_13}` and avoids `V_2`. That gives 28 sets, and the text
  counts 7 of them. The general `k` is not checked.

[Figure 1](https://faculty.sites.iastate.edu/jtian/files/inline-files/ecml-19-cmr.pdf#page=2) ·
[Figure 3](https://faculty.sites.iastate.edu/jtian/files/inline-files/ecml-19-cmr.pdf#page=8) ·
[Figure 4](https://faculty.sites.iastate.edu/jtian/files/inline-files/ecml-19-cmr.pdf#page=9)

## Proposition 1 on finite distributions

[Recovery.lean](../../OpenCausalScience/Papers/SaadatiTian2019/Recovery.lean)
proves the probabilistic step of Proposition 1 for a finite rational
distribution. `m_adjustment_eq_adjustment` shows that Eq. (2) equals the
adjustment formula, Eq. (1), term by term. Its hypotheses are
`Y ⊥ R_W | X, Z`, `Z ⊥ R_W` and `P(x, z, R_W = 1) > 0` whenever `P(z) > 0`.
`proposition1` adds the hypothesis that Eq. (1) identifies the effect. In the
paper this follows from condition (a) and the adjustment criterion. The two
independences replace the d-separations (b) and (c) through the global
Markov property, which is not formalized here. The do-operator is not
modeled: the effect is a number that Eq. (1) is assumed to equal.

Theorem 1 remains open in both directions. Sufficiency beyond
Proposition 1, for example for `{V_m1, V_m2}` in Figure 3, needs the
do-calculus argument the paper alludes to.

## Runs of Algorithm 1 without output

[ListMAdj.lean](../../OpenCausalScience/Papers/SaadatiTian2019/ListMAdj.lean)
defines `Outputs`, the outputs of all runs of `ListSepConditions`. The test at
line 6, including the `FindSep` oracle, is an arbitrary Boolean function of
`I` and `E`, and line 10 may choose any eligible variable. Indicators reach
`I` or leave `E` only together with their variable (lines 14–16), and an
output requires `I = E` (line 7). `no_output_of_stuck` proves that no run
outputs anything once `E \ I` contains an indicator whose variable has left
`E`, or a partially observed variable whose indicator has left `E`.
`no_output_of_split_pair` shows that line 3 creates such a configuration
whenever `D_pcp(X, Y)` contains exactly one of `V` and `R_V` for a partially
observed `V` outside `X ∪ Y`.

[OrphanIndicator.lean](../../OpenCausalScience/Papers/SaadatiTian2019/OrphanIndicator.lean)
gives two four-vertex m-graphs with always-observed `X` and `Y`. In the
first, `X → M → Y` with `M` partially observed and `R_M` isolated.
`D_pcp(X, Y)` contains `M` but not `R_M`, so line 3 leaves `E = {R_M}` and
`I = ∅`, and line 10 has nothing to choose. `orphan_empty_satisfies` and
`orphan_no_output` show that the empty set satisfies Definition 8 while no
run outputs any set. `list_m_adj_incomplete` concludes that the
completeness claim of Theorem 2 fails for every line-6 test. The call made
at line 4 also contradicts the listing claim of Proposition 3, whose family
contains the empty set by conditions (b)–(d) for `Z = ∅`. In the second graph,
`X → Y → R_V` with `V` partially observed and isolated. Line 10 must choose
`V`, and line 14 skips it because `R_V ∉ E`. `excluded_no_output` shows that
no run outputs anything, although `excluded_empty_satisfies` shows that the
empty set satisfies Definition 8.

The polynomial-delay results (Proposition 4 and Theorem 3), Algorithm 2 with
Theorems 4–5, and the ms-adjustment criterion of Section 5 (Definitions 10–11
and Theorem 6) are not examined. Related records:
[Perković et al. (2018)](perkovic-et-al-2018-dag-adjustment.md) ·
[Mohan, Pearl and Tian (2013)](mohan-et-al-2013-missing-data.md)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | ECML PKDD 2019, author PDF | Source comparison of Definitions 5–8, Algorithm 1 and Theorem 2 | `gpt-6.3-astra` | `persistent` | **Corrected.** The enumeration claim requires finding the valid empty set as well. The isolated-indicator example concerns this completeness direction. Proposition 3 precedes Algorithm 1 on PDF p. 10. |
