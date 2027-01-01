# Choo and Shiragur (2023), $r$-adaptive causal discovery

<!-- topic: Experimental design -->

[Paper index](../paper-checks.md)

## A current round with one unresolved clique

CGA's `choose_r_adaptive_interventions` returns the current batch in vertex order, with one singleton experiment per selected vertex. When the sole unresolved component is a clique, the ordinary-round shortcut selects its entire vertex set. The final-round rule takes every vertex incident to an unresolved line, which gives the same batch in this case. With no unresolved line, a valid call returns an empty batch. Round indices are zero-based. [UAI 2023, Algorithm 2, line 5](https://proceedings.mlr.press/v216/choo23a/choo23a.pdf#page=8)

[SingleCliqueRound.lean](../../OpenCausalScience/Papers/ChooShiragur2023RAdaptivity/SingleCliqueRound.lean) represents the already identified component by its membership predicate. `valid_round_selects_members` checks the common selection rule. `valid_round_without_lines` and `out_of_range_round` distinguish the empty batch from an invalid round index.

`chosen_clique_round_identifies` gives the graphical consequence. The prior perfect-intervention target family is conservative, every remaining undirected edge has both endpoints in the clique, and feedback comes from the true compatible DAG. Appending the selected vertices as separate singleton targets separates each remaining line. The existing `identified_of_separates_lines` then proves that the augmented class has one DAG edge set. [Perfect cut criteria](hauser-buhlmann-2014-active-learning.md#sufficiency-and-the-binary-coloring-construction)

The [triangle replay](../../replay/SingleCliqueRound.lean) reproduces the ordinary round in the CGA test. It also checks the final round with a still-unresolved clique, an empty batch after resolution, and an invalid index. Each case supplies its own current state. The Lean selector takes natural-number round arguments and a precomputed component. The clique-tree partition, general effective-round calculation, multiple components, and the full adaptive approximation bound are separate obligations. [JSON](../../replay/fixtures/single-clique-round.json)

```sh
lake build OpenCausalScience.Papers.ChooShiragur2023RAdaptivity.SingleCliqueRound
lake env lean -DwarningAsError=true replay/SingleCliqueRound.lean
```

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | UAI 2023, PMLR 216 | Source comparison of Algorithm 2, current and last rounds | `gpt-6.3-astra` | `persistent` | The unresolved clique gives a batch of singleton targets. The record separates this special case from the general adaptive bound. |
