# Kivva et al. (2022), Example 2

<!-- topic: Identification -->
<!-- index-anchor: kivva-et-al-2022-example-2 -->

[Paper index](../paper-checks.md)

> **Verified discrepancy** · [Example 2, two probabilities](#the-two-printed-probabilities) · The printed probabilities are twice the exact cell masses. The two models still disagree on the target.

## The two printed probabilities

The [proceedings PDF, pp. 4–5](https://proceedings.mlr.press/v180/kivva22a/kivva22a.pdf) has SHA-256 `8e677c27d3f725e404b97123b7068e16ebf6f7c9be067241e41e0ac3763bb2ea`. [Example2.lean](../../OpenCausalScience/Papers/KivvaEtAl2022/Example2.lean) encodes the two displayed binary kernels. At `do(X₁=0, X₂=1)` it finds `P(Y₁=0, Y₂=0)` equal to `2/9` and `5/18` when averaging the two equally weighted values of `U₂`. The printed values `4/9` and `5/9` are twice these probabilities. The outcomes still differ. The observational laws agree and give zero weight to off-diagonal treatment assignments, placing the example outside the positive model class of Definition 5.

## Exact sources and district assembly

Definition 5 takes the known ADMG and complete kernels
`Q[A] = P(A | do(V ∖ A))` for each supplied free set `A`, at all
assignments of both free and intervened variables. The full observational
law must be strictly positive over the finite observed domains, even
when it is absent from the supplied collection. The target is the entire
interventional outcome table, at every assignment of outcomes and
interventions.

Theorem 1 characterizes identification of one target district from
the entire collection by a single source that contains that district and
identifies its causal factor in the corresponding induced graph.
Algorithm 2 applies the test to every district of the outcome ancestors
after removing treatment vertices. It assembles a product of the
district factors and marginalizes retained nonoutcomes.
[Definition 5](https://proceedings.mlr.press/v180/kivva22a/kivva22a.pdf#page=3) · [Theorem 1](https://proceedings.mlr.press/v180/kivva22a/kivva22a.pdf#page=5) · [Theorem 2 and Algorithm 2](https://proceedings.mlr.press/v180/kivva22a/kivva22a.pdf#page=6)

[SourceAssembly.lean](../../OpenCausalScience/Papers/KivvaEtAl2022/SourceAssembly.lean)
uses the [existing declared-source search](correa-lee-bareinboim-2021-counterfactual-identification.md#ctfidu-source-selection)
on a supplied list of target districts.

- `recover_district_iff` checks the source containment and local
  reachability criterion for a district in the Lean graph.
- `recover_districts_eq` starts with each selected complete source
  kernel, extracts its component and executes the local proof plan.
  When every requested district has such a source, it returns exactly
  the target kernels under the local kernel-operation laws.
- `assemble_recovers_target_marginal` proves the sum of products
  returns the target marginal given the factorization for the
  supplied districts and the list of cells to sum.

The [finite-SCM Tian companion](tian-pearl-2003-q-decomposition.md#the-identify-recursion)
supplies causal-factor probability laws for its own model. The OCS
reference assembly has not yet been instantiated with that model for
the full query. The positive separating-model construction for Theorem 1,
and the full probability necessity argument for Algorithm 2, remain open.
The [CGA gID implementation at `61cc073`](https://github.com/snu-causality-lab/cga/blob/61cc073a94cba296da1a539e0325eec16d5e355c/python/src/causal_graph_algorithms/generalized_identification.py)
uses the positive-domain district criterion. Its tests and symbolic
expression constructors are separate from the Lean reference proof.

The [Lee–Correa–Bareinboim erratum record](lee-correa-bareinboim-2019-gid.md)
documents its distinct input-positivity formulation and revised
countermodel equations. The [conditional gID record](kivva-et-al-2023-conditional-general-identifiability.md)
documents the positive conditional extension.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-19 | [UAI 2022 proceedings](https://proceedings.mlr.press/v180/kivva22a.html) | Example 2. Enumerated all 16 observational cells and the two targets. Eight cells are zero and the target values are $2/9$ and $5/18$. | `gpt-6.2-sol` | `ultra` | [Paper record](kivva-et-al-2022-general-identifiability.md) |
| 2027-01-01 | UAI 2022, PMLR 180 | Source comparison of Example 2 and Definition 5 | `gpt-6.3-astra` | `persistent` | Averaging over the two equally weighted latent states halves the two printed masses. The intervention still separates the models outside strict positivity. |
