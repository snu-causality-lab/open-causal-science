# Correa, Tian and Bareinboim (2019), causal identification under selection

<!-- topic: Selection recovery -->

[Paper index](../paper-checks.md)

> **Verified counterexample** · [Theorem 2, necessity](#where-the-selected-only-rc-procedure-stops) · RC stops on a six-vertex graph where adjustment using the selected sample recovers the same effect.
> **Verified counterexample** · [Theorem 5, subsumption](#when-generalized-adjustment-uses-an-external-margin) · Generalized adjustment uses the population margin `P(C)` on a seven-vertex graph where IDSB stops.

These checks use the AAAI paper and its technical report R-38,
November 2018, SHA-256
`035d09019e49a061a2e1a2e4279bde2745ebc79dced42f0ba341225d8be75a60`.
The external-data setting supplies a complete selected joint
`P(V | S=1)` and one unbiased joint margin from the same population.
[AAAI proceedings](https://ojs.aaai.org/index.php/AAAI/article/view/4125) ·
[Technical report R-38](https://causalai.net/r38.pdf)

## IDSB and the external population margin

[PopulationMargin.lean](../../OpenCausalScience/Papers/CorreaTianBareinboim2019/PopulationMargin.lean)
proves Lemma 1's substitution of a selected conditional and a
population margin. At a supported cell, equality of the conditional
shape gives equality of the reconstructed cell and the true
population cell. The reconstruction is undefined when the selected
denominator is unsupported.

[HybridDistrict.lean](../../OpenCausalScience/Papers/CorreaTianBareinboim2019/HybridDistrict.lean)
checks the eligibility test in Theorem 3. Every vertex of an eligible
district that is ancestral to the selection district, and every
current parent of such a vertex, is present in the available source.
The closed child set includes the unavailable vertices themselves.
`hybrid_factor_eq` proves the product in equation (6) from the
corresponding local prefix identities and support. It chooses the
population prefix inside the selection ancestry and the selected
prefix outside it. The graph-to-kernel implications for those
prefix identities are premises of this product check.
[R-38, Lemma 1 and Theorem 3](https://causalai.net/r38.pdf#page=4)

## Figures 2 and 3

[GraphCases.lean](../../OpenCausalScience/Papers/CorreaTianBareinboim2019/GraphCases.lean)
checks the population extension and district steps in all three
examples.

- Figure 2(a) expands the external margin on `Z` to `{Z,X,Y}`
  and checks that the selected prefixes recover the districts of
  `X` and `Y`. The target ancestral graph retains `R,Z,Y`
  before separately summing the first two coordinates.
- Figure 2(b) permits ordinary `Identify` on `{W₁,X,Y}`
  once the population joint is recovered. Lean checks that no
  adjustment pair works with either advertised margin.
  [Figure2B.lean](../../OpenCausalScience/Papers/CorreaTianBareinboim2019/Figure2B.lean)
  proves equation (23) on finite rational product-noise models of
  the figure. At fixed `W₂`, each selected conditional cell
  reweighted by `P(W₁)` gives the corresponding primitive cell
  on that `W₁` stratum. The ratio is taken after summing the strata,
  and equals the response under `do(X)`.
- Figure 3(a) checks the population extension from
  `{V₂,V₃,V₆}` and the post-intervention ancestor districts.
  The Figure 4 trace checks which districts the external-margin
  test makes available for division and which vertices are removed
  by the two ancestral restrictions.

These examples exercise both direct use of a population projection
and the RCE reduction. The general IDSB soundness theorem and
full latent-projection interface are separate results.
[R-38, Figures 2–4 and equation (23)](https://causalai.net/r38.pdf#page=7)

## Where the selected-only RC procedure stops

The independent [public CGA fixture](https://github.com/snu-causality-lab/cga/blob/v0.2.0a1/tests/fixtures/papers/correa_tian_bareinboim_2019_rc.json)
uses `W → X → Y`, `A → S`, `B → S`, `W ↔ Y`, `W ↔ A`,
and `X ↔ B`. Lean checks the original RC plan on this graph.
Its target district is `{Y}`, every vertex is an ancestor of
`Y` or `S` in the original graph, and every original district
meets the ancestors of `S`. The plan stops at line 3.

The same graph satisfies the
[generalized adjustment criterion](correa-tian-bareinboim-2018-selection-adjustment.md)
with adjustment `{W,A}` and an empty external adjustment set.
The published adjustment result therefore gives
`Σ_{w,a} P(y | x,w,a,S=1) P(w,a | S=1)` on supported cells.
Lean also checks the relevant graphical separation both before and
after conditioning on `A`. The two routes give a counterexample to
the necessity direction of the selected-only claim in Theorem 2.
[R-38, Algorithm 1 and Theorem 2](https://causalai.net/r38.pdf#page=3)

In Appendix B's second case, the directed path from `W` to the
target is `W → X → Y` in this graph. The proper back-door graph
deletes `X → Y`. Its remaining `Y ↔ W ↔ A → S` path has a closed
collider at `W`. Lean checks separation of `Y` and `S` in that graph,
so Theorem 1's antecedent is false in this example.
[R-38, Appendix B](https://causalai.net/r38.pdf#page=12)

## When generalized adjustment uses an external margin

Add `C → Y` and `C → S` to the six-vertex graph above and supply the
population margin `P(C)`. The [generalized adjustment criterion](correa-tian-bareinboim-2018-selection-adjustment.md#graphical-criterion)
accepts the pair `({W,A,C}, {C})`. In the proper back-door graph,
`{W,A,C,S}` separates `X` from `Y` and `{C}` separates `Y` from
`S`. The formula is
$\sum_{w,a,c} P(y\mid x,w,a,c,S=1) P(w,a\mid c,S=1) P(c)$.
[R-29-L, Definition 9 and Corollary 2](https://causalai.net/r29.pdf)

In R-38 Algorithm 3, every vertex is an ancestor of the outcome or
selection, the recovered population set is only `{C}`, and the target
ancestral set is `{C,Y}` after removing `X`. The `{C}` factor is
given. For `{Y}`, the intersection of its closed parent set with the
non-population vertices is `{X,Y}`, so the line 5 equality with the
empty hidden subset fails and the algorithm calls RCE.
[Algorithm 3](https://causalai.net/r38.pdf#page=6)

[ExternalDominance.lean](../../OpenCausalScience/Papers/CorreaTianBareinboim2019/ExternalDominance.lean)
checks the adjustment pair, IDSB's ancestral sets and closed parents,
and the possible RCE reductions. RCE first divides by the eligible
`{C}` factor. After that division no current district is eligible
in the original target call or its smaller subcalls. Each of those
subcalls retains `A` and `B`, parents of `S` that are still outside
the available population variables. The last subproblem has
`{A,B,S}` and admits no further reduction. This supplies the
graph-level stopping decision in Algorithm 2.

The corresponding CGA regression obtains the adjustment expression
and compares it with direct intervention on a positive finite binary
SCM. The external population margin is used in the evaluation. IDSB
reports the query unresolved. This refutes the direction of Theorem 5
and Lemma 12 claiming that IDSB succeeds whenever generalized
adjustment can recover the effect. The positive Figure 2(b) comparison
shows that IDSB can succeed where generalized adjustment fails.
[R-38, Theorem 5](https://causalai.net/r38.pdf#page=7) · [Lemma 12](https://causalai.net/r38.pdf#page=14)
· [Appendix D](https://causalai.net/r38.pdf#page=15)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-19 | [AAAI 2019 proceedings and November 2018 R-38](https://doi.org/10.1609/aaai.v33i01.33012744) | Algorithms 2–3, Theorem 5 and R-38 Lemma 12. Checked the new external-margin counterexample and the opposite Figure 2(b) direction. | `gpt-6.2-sol` | `ultra` | [When generalized adjustment uses an external margin](#when-generalized-adjustment-uses-an-external-margin) |
| 2027-01-01 | R-38, November 2018 and R-29-L, June 2018 | Source comparison of Theorems 2 and 5 and the adjustment comparison | `gpt-6.3-astra` | `persistent` | **Corrected.** Identified the exact R-29-L text. The two objections concern RC necessity and IDSB subsumption with different available distributions. Lemma 12 is on PDF p. 14. |
