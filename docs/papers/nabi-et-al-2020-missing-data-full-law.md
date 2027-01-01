# Nabi, Bhattacharya and Shpitser (2020), full-law identification with missing data

<!-- topic: Missing data -->

Theorems 1–2 characterize full-law identification in a missing-data DAG by
the absence of self-censoring and colluders, under response positivity.
Theorems 3–4 extend the criterion to missing-data ADMGs using colluding paths.
[ICML 2020, §§5–6](https://proceedings.mlr.press/v119/nabi20a.html)

## One binary variable with self-censoring

[The Lean companion](../../OpenCausalScience/Papers/NabiEtAl2020/SelfCensoring.lean)
checks the obstruction from the direct edge from the true variable to its
response indicator. The missingness graph has one true variable, one response
indicator and the deterministic proxy. The proxy equals the true variable when
the indicator is one and is missing otherwise.

`Law.factorizes` gives the two stochastic factors of this graph for any
strictly positive normalized binary table. `observed_eq_iff` gives the exact
conditions for two tables to have the same observed law. They agree on each
observed cell and on the total mass of the two missing cells.

The concrete pair has observed mass one quarter for either observed value and
one half for missingness. Its target probability of one is one half in the
balanced law and five eighths in the self-censoring law. All conditional
response cells exceed one quarter. `positive_self_censoring_counterpair`
checks both the difference in the full law and the difference in the target.
`no_universal_target_recovery` rules out a recovery function on the observed
law for this model. These two laws are a constructed instance of Theorem 2's
obstruction. The general full-law results for colluders and odds-ratio recovery remain
open here.

## Reading a colluding path from a mixed graph

[ColludingPaths.lean](../../OpenCausalScience/Papers/NabiEtAl2020/ColludingPaths.lean)
checks the path predicate in §6. A path may be a single edge. On a longer
path, the first and last edges must have an arrowhead at their interior
ends, and each edge between interior vertices has two arrowheads. A
separate vertex predicate excludes deterministic proxies. The theorem
`colluding_path_iff_bidirected_interior` gives exactly the decomposition
used for the CGA search through bidirected edges. This is a graph theorem
for the obstruction predicate. The general odds-ratio functional and the
proof that this predicate characterizes full-law identification remain open
in Lean.

## Odds-ratio normalization with two response variables

[OddsRatio.lean](../../OpenCausalScience/Papers/NabiEtAl2020/OddsRatio.lean)
checks Equation (2) at a fixed stratum with two response variables.
The two reference conditionals are represented by the corresponding
row and column odds. `weight_eq_scaled_cell` proves that each
reference weight is proportional to its joint cell, and
`normalized_weights_eq_cell` recovers the normalized table when the
reference cells have support. The proof starts with the conditional
ratios. Deriving them from the observed proxies and extending the
argument to an arbitrary number of response variables are separate
parts of Theorem 3.
[Equation (2)](https://proceedings.mlr.press/v119/nabi20a/nabi20a.pdf#page=7) · [Theorem 3](https://proceedings.mlr.press/v119/nabi20a/nabi20a.pdf#page=8)

## Reconstruction from masked pattern masses

[PatternFactorization.lean](../../OpenCausalScience/Papers/NabiEtAl2020/PatternFactorization.lean)
checks the response-pattern recursion used by CGA. For a missing set
$S$, the factor $h_S$ depends only on the observed entries. The
observed mass for $S$ is $h_S$ times the sum over completions of the
product of factors indexed by proper subsets of $S$. Given this
factorization and nonzero denominators, `recover_eq_factor` proves by
induction that the division recursion recovers every factor. The
complete-case step uses the empty product and a single completion.
The next section derives the factorization on Cartesian support.
[Sadinle and Reiter (2017), Theorem 1](https://doi.org/10.1093/biomet/asw063)

## ICIN and full-law recovery on Cartesian support

[GraphicalICIN.lean](../../OpenCausalScience/Papers/NabiEtAl2020/GraphicalICIN.lean)
proves that absence of a colluding path separates each true variable
from its response indicator given the other vertices in the graph
with deterministic proxy edges removed. Under the corresponding
global Markov implication, `no_colluding_implies_icin` derives the
conditional response odds identities.

[ICIN.lean](../../OpenCausalScience/Papers/NabiEtAl2020/ICIN.lean)
constructs the subpattern enumeration and proves that ICIN makes
each response-pattern interaction constant on its completion fiber
when supported substantive values form a Cartesian product.
`full_law_eq_recover` then identifies the finite joint masses from
their observed pattern sums, with nonzero supported cells and
nonzero masked masses. The arbitrary colluding-path nonidentification
construction remains open.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | ICML 2020, PMLR 119 | Source comparison of Theorems 1–4 | `gpt-6.3-astra` | `persistent` | **Corrected.** Eq. (2) and Theorem 3 are on PDF pp. 7 and 8. The DAG criterion uses self-censoring and colluders. The mixed-graph extension uses colluding paths and response positivity. |
