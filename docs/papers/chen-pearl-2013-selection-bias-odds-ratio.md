# Chen and Pearl (2013), odds-ratio recovery under selection bias

<!-- topic: Selection recovery -->

[Paper index](../paper-checks.md)

> **Verified discrepancy** · [Figure 9(c)](#figures) · The text describes Figure 9 as free of resilient paths. Figure 9(c) contains the Type 2 path `X → Y ← W₃ → W₂ → S`, so Theorem 1 gives non-recoverability. Lean also checks that no ordered covariate set satisfies Equation 1.

These checks use the AISTATS 2013 paper, PMLR 31:170–177, with PDF SHA-256
`ac06533855c862c4341b4029ba4677c7e2c7f33b13ed3e91701e39b4e2865b41`.
PDF page 1 is proceedings p. 170. The paper assumes a DAG
in which `S` is a sink and the edge `X → Y` is present, binary `X` and `Y`,
and a set `C` of `X`-independent covariates.
[PMLR page](https://proceedings.mlr.press/v31/chen13b.html) ·
[PDF](https://proceedings.mlr.press/v31/chen13b.pdf)

## Odds ratio and collapsibility

[OddsRatio.lean](../../OpenCausalScience/Papers/ChenPearl2013/OddsRatio.lean)
works with strata, which are Boolean events of a finite rational
distribution, and with the shared cross-product independence statements.
`oddsRatio` is the cross-product ratio of the four `X, Y` cells, and
`odds_quotient_eq_odds_ratio` proves that it equals the quotient of
conditional odds in Definition 1 when the cells are nonzero.
`odds_ratio_collapsible` is Lemma 1: either
`(X ⊥ T | Y, U)` or `(Y ⊥ T | X, U)` gives
`OR(Y, X | T = t, U = u) = OR(Y, X | U = u)` whenever the four cells of the
finer stratum are nonzero. `odds_ratio_recursive` applies the lemma to a list
of tests removed from the end, as in the sufficiency direction of Theorem 4.
`odds_ratio_recoverable` derives the equality of Definition 2 for two
distributions that agree on the selected distribution of the observed
variables (`SameSelectedDistribution`, written without division).
[Definitions 1–2 and Lemma 1](https://proceedings.mlr.press/v31/chen13b.pdf#page=2)

## Equation 1 and recovery

Theorem 4 in the Appendix, quoted from Bareinboim and Pearl (2012), asks for
an ordered set `Z = (Z₁, …, Zₙ)` of observed variables such that, with
`Z^S = (Z, S)`, each `Zᵢ^S` is d-separated from `X` given `C, Y, Z₁^S, …, Zᵢ₋₁^S`
or from `Y` given `C, X, Z₁^S, …, Zᵢ₋₁^S` (Equation 1).
[Recovery.lean](../../OpenCausalScience/Papers/ChenPearl2013/Recovery.lean)
proves the sufficiency direction when every variable is binary; the paper
requires this only of `X` and `Y`. The graph enters through the explicit
hypothesis `VertexMarkov`: a d-separation of two vertices by a list gives
the independence of their coordinates given the listed coordinates. Every
distribution compatible with `G` has this property by the global Markov
property recorded for
[Lauritzen et al. (1990)](lauritzen-et-al-1990-directed-markov-fields.md),
but the repository does not yet derive it for an arbitrary supplied joint
distribution, so it is assumed for each distribution. Under it,
`recursively_collapsible_of_equation_one` turns Equation 1 into the
collapsibility steps,
`odds_ratio_selected_eq` is the clause
`OR(Y, X | C) = OR(Y, X | C, Z, S = 1)`, and
`odds_ratio_recoverable_of_equation_one` gives Definition 2 when the four
cells of the stratum `C = c, Z = z, S = 1` are nonzero in both
distributions. `figure2_recoverable` and `figure7_recoverable` apply it to
the orderings `(W)` and `(W₁, W₂, W₄)`.
[Theorem 4](https://proceedings.mlr.press/v31/chen13b.pdf#page=5)

## Resilient paths and the drainage graph

[Criterion.lean](../../OpenCausalScience/Papers/ChenPearl2013/Criterion.lean)
represents a path as a duplicate-free vertex list with adjacent consecutive
vertices. A path is not blocked by `W` when each collider is in
$\mathrm{An}(W)$ and each other interior vertex is outside `W`.
`mem_pathsBetween` proves that the enumerator `pathsBetween` lists exactly
the simple paths between two vertices, so the Boolean tests below are exact
for the path definitions. The Boolean tests and the predicates are related
by `hasResilientPath_iff` (Types 1–3 of Definition 3 and their
generalization to a node in Definition 4), `nonResilient_iff`
(Definition 5), `mem_drains` and `drainageEdgeBool_iff` (Definition 6),
`chenPearlTest_iff` (the condition of Theorem 2) and `equationOne_iff`
(Equation 1). The separation statements use `DAG.dSeparated` and its
correctness theorems from [Verma and Pearl (1990)](verma-pearl-1990-dag-equivalence.md).
[Definition 3](https://proceedings.mlr.press/v31/chen13b.pdf#page=3) ·
[Definitions 4–6 and Theorem 2](https://proceedings.mlr.press/v31/chen13b.pdf#page=4)

Two readings are fixed in Lean. A drain must have at least one collider, as
"a path between `X` and `Y` with colliders" says; this excludes `X → Y`. The
drainage graph `drainage` also omits the edge `X → Y`, as every drainage graph
drawn in the paper does. In Figure 8(a) the only directed path from the drain
collider `W₁` to `S` is `W₁ → X → Y → W₃ → S`, so the literal wording of
Definition 6 would keep `X → Y`, and the test `(X ⊥ Y | S, C, Z)_Ĝ` would then
always fail. In the figures, `Z` ranges over the observed covariates other
than `X`, `Y` and `S`.

## Figures

[Figures.lean](../../OpenCausalScience/Papers/ChenPearl2013/Figures.lean)
checks every DAG of the paper with `C = ∅`. Figures 3, 4 and 5 have the Type
1, 2 and 3 resilient paths named in Section 3.1 (`type_one`, `type_two`,
`type_three`), and no ordered set of their covariates satisfies Equation 1.
Figures 1, 2, 7(a), 8(a) and 9(a) have no resilient path, and their drainage
graphs are Figures 6, 7(b), 8(b) and 9(b), with an empty graph for Figure 1.
`Agreement` states that the covariate sets accepted by Theorem 2 are exactly
the sets listed in the text and exactly the sets with an ordering that
satisfies Equation 1: `{W}` for Figure 2; `{W₁, W₂, W₄}`, `{W₁, W₃, W₄}` and
`{W₁, W₂, W₃, W₄}` for Figure 7; `{W₂}`, `{W₁, W₂}`, `{W₂, W₃}` and
`{W₁, W₂, W₃}` for Figure 8; none for Figure 9(a).
[Figures 3–5](https://proceedings.mlr.press/v31/chen13b.pdf#page=3) ·
[Figures 6–8](https://proceedings.mlr.press/v31/chen13b.pdf#page=4) ·
[Figure 9](https://proceedings.mlr.press/v31/chen13b.pdf#page=5)

For Figure 9(c), `type_two_straight` exhibits the Type 2 resilient path
`X → Y ← W₃ → W₂ → S` built from straight arrows only. The path has a
collider at `Y` and is open given `Y` (with `C = ∅`). The figure also draws
two crossing arcs. Read as `W₁ → Y` and `W₃ → X`, they make `W₁`, `W₂` and
`W₃` resilient, which matches the text's remark on `W₁` and `W₃`, and they
create resilient paths of all three types (`all_types_with_arcs`). With the
arcs, the drain `X ← W₃ → W₂ ← W₁ → Y` adds `W₃ → X` and `W₁ → Y` to the
drainage graph, which Figure 9(d) omits; Figure 9(d) is the drainage graph of
the straight arrows (`drainage_straight`). Under either reading the DAG has
a resilient path, so Theorem 1 still gives the conclusion that `OR(Y, X)` is
not recoverable, and no ordered candidate set satisfies Equation 1
(`agreement_with_arcs`, `straight_test`). Theorem 2 requires absence of
resilient paths. In the straight-arrow graph, its drainage separation
predicate alone accepts `{W₁}` (`straight_test`). The Type 2 path puts
that graph outside the theorem's domain. The text's claim that no
non-resilient set passes the predicate holds for the graph with the
crossing arcs, while Figure 9(d) draws the drainage graph without them.

From the Open Causal Science checkout, check the Figure 9 declarations with
`lake build +OpenCausalScience.Papers.ChenPearl2013.Figures`.

In Section 3.2 the text justifies the last step for Figure 2 by
`(X ⊥ W | Y, S)_G`. Conditioning on the collider `S` opens `X → S ← W`, so
that statement fails (`collider_opened`). The step needs `(X ⊥ W | Y)_G`,
which holds and is the statement used in Section 2.2 (`section_two_steps`).

[NonRecoverable.lean](../../OpenCausalScience/Papers/ChenPearl2013/NonRecoverable.lean)
builds two distributions that factor along Figure 5 as
`P(w) P(x | w) P(y | x, w) P(s | w)`. They agree on the selected
distribution of `W, X, Y`, and `OR(Y, X)` is `25/9` in one and `99/35` in
the other (`not_recoverable`). This is a concrete instance of Theorem 1 for
the Type 3 resilient path `X ← W → Y`.

## Relation to Bareinboim and Pearl (2012)

The paper states its relation to the earlier test directly: "we show that the
criterion proposed by Bareinboim and Pearl (2012) is equivalent to a
nonrecursive criterion" (p. 170), and the conclusion adds that the criterion
"can be implemented using linear-time algorithms" (p. 174). Theorem 4
restates the earlier recursive criterion, a search over ordered sequences
`Z = (Z₁, …, Zₙ)` that applies Lemma 1 one variable at a time. Theorem 2
replaces it, when there is no resilient path, by one d-separation test on
the drainage graph over unordered sets of observed non-resilient covariates
in $\mathrm{An}(C \cup S)$; resilient paths alone decide non-recoverability by
Theorem 1. In Lean both criteria are executable. On Figures 1, 2, 7(a), 8(a)
and 9(a), which have no resilient path, they accept the same covariate
sets. In Figure 9(c) with the arcs, both raw predicates reject every
candidate. This last comparison falls outside Theorem 2's domain. The general equivalence, which the
Appendix derives from Theorem 4 through Theorem 5 and Lemma 3, is not
proved. Related selection records:
[Bareinboim, Tian and Pearl (2014)](bareinboim-tian-pearl-2014-selection-recovery.md),
[Bareinboim and Tian (2015)](bareinboim-tian-2015-selection-recovery.md),
[Correa, Tian and Bareinboim (2018)](correa-tian-bareinboim-2018-selection-adjustment.md).

## Open

Theorem 1 is not proved in general. Lean gives the two Figure 5
distributions and shows that no ordering satisfies Equation 1 on Figures
3–5. Theorem 2, with Theorem 5 and Lemma 3 of the Appendix, is checked only
on the paper's figures. The necessity direction of Theorem 4 and the global
Markov property behind `VertexMarkov` are not formalized. Neither are
covariates with more than two values in the recovery theorem or the
linear-time algorithms of Section 4.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | AISTATS 2013, PMLR 31 | Source comparison of Figure 9(c), p. 174 and Theorem 1 | `gpt-6.3-astra` | `persistent` | The drawing contains X→Y←W₃→W₂→S despite the accompanying exclusion of resilient paths. The issue concerns the example. |
