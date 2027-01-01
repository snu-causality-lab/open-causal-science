# Addanki et al. (2020), intervention incidence and p-colliders

<!-- topic: Experimental design -->

[Paper index](../paper-checks.md)

## Strongly separating designs

For each ordered pair of distinct observed vertices $(i,j)$, one
experiment targets $i$ and leaves $j$ untargeted. The existing
[Hyttinen et al. record](hyttinen-eberhardt-hoyer-2013-experiment-selection.md#eq-2-the-ordered-pair-condition)
proves the antichain characterization and exact experiment budget
for this incidence condition. The matching lower bound uses the
Sperner proof in the analysis package. [ICML 2020, §3](https://proceedings.mlr.press/v119/addanki20a/addanki20a.pdf)

[StrongSeparation.lean](../../OpenCausalScience/Papers/AddankiEtAl2020/StrongSeparation.lean)
proves that distinct, equal-weight rows within each class are
incomparable and that a column marker exclusive to each class makes
rows from different classes incomparable. This captures the incidence
argument for row-weight markers and permits dedicated singleton
columns. `five_vertex_budget_four` checks the five rows of weight two
in the CGA example and gives total targeting cost 18 for vertex costs
$(5,1,1,1,1)$. CGA compares the feasible generated constructions with
a constant-weight baseline. The weighted approximation guarantee and
global minimum-cost selection are outside the Lean result.

## Explicit latent-root paths

[PColliders.lean](../../OpenCausalScience/Papers/AddankiEtAl2020/PColliders.lean)
checks finite graph queries for Definition 4.2. The query looks for an
observed interior vertex with both arrows pointing into it on one
simple path between distinct observed endpoints. It also requires
reflexive ancestry of an observed parent of either endpoint. The known
DAG can include exogenous latent roots with exactly two observed
children. The fixture uses the existing `DAG.conditioningAncestors`
closure on the observed endpoint parents. [ICML 2020, §4 and Definition 4.2](https://proceedings.mlr.press/v119/addanki20a/addanki20a.pdf)

`figure_one_pcolliders` expands the dotted paths in the CGA Figure 1
example with two explicit latent roots. It finds only $k$ in both
endpoint orders and none after deleting $k\to p$, where $p$ is the
observed parent used as an ancestry witness. In
`repeated_route_is_not_a_witness`, $k$ remains eligible by ancestry
and has two incoming arrows, yet no simple endpoint path goes through
both arrows at $k$. These are finite graph checks on supplied DAGs.
The general correctness of the path enumerator, the CGA search
budget, and recovery from interventional distributions remain open.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | ICML 2020 | Source comparison of §3 and Definition 4.2 | `gpt-6.3-astra` | `persistent` | The ordered-pair design and the collider ancestry test are separate. The incidence argument does not establish weighted optimality. |
