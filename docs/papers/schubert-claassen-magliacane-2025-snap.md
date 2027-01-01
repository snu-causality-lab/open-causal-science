# Schubert, Claassen and Magliacane (2025), Sequential Non-Ancestor Pruning

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)

The Lean results cover ancestral restriction of a CPDAG and retention
in the marginal round of SNAP. CGA exposes that round as the exact-CI
prefilter `snap_zero`. [AISTATS 2025 proceedings](https://proceedings.mlr.press/v258/schubert25a.html)

### Lemma 3.1

On a possibly ancestral set, the induced CPDAG has the same adjacencies,
compelled arrows and reversible edges as the CPDAG of the induced DAG.
In a CPDAG, a vertex is a possible ancestor if it is an ancestor in some
DAG in the class. A possibly ancestral set contains every possible
ancestor of each of its members. Lean checks this condition by requiring
the set to be parent-closed in every member of the class.
Vertices outside the selected set are isolated to keep the original labels.
[AISTATS 2025 proceedings](https://proceedings.mlr.press/v258/schubert25a.html) ·
[Definition 2.1](https://proceedings.mlr.press/v258/schubert25a/schubert25a.pdf#page=2) ·
[Lemma 3.1](https://proceedings.mlr.press/v258/schubert25a/schubert25a.pdf#page=4)

To show both directions, the proof restricts every DAG in the full
equivalence class and extends every equivalent induced DAG by retaining the
original outside arrows. For extension, it suffices that the set is
ancestral in the representative used to extend it. The proof uses the
existing equivalence between graphical conditional independence and
equality of skeletons and unshielded colliders.
[AncestralRestriction.lean](../../OpenCausalScience/Papers/SchubertEtAl2025/AncestralRestriction.lean) ·
[Verma and Pearl (1990)](verma-pearl-1990-dag-equivalence.md)

This formalizes the graph statement. Its interpretation using a marginal
observational distribution is separate.

## Order-zero retention

[MarginalPruning.lean](../../OpenCausalScience/Papers/SchubertEtAl2025/MarginalPruning.lean)
checks the marginal round of Algorithm 1 and its collider orientations from
Algorithm 3. A true arrow out of a vertex can extend any marginally open walk
to that vertex. An estimated collider head at the source of that true arrow
would require a marginal separation that this extended walk contradicts.
`arrow_retains_forward_mark` then guarantees a traversable edge for every
true arrow. `retained_parent_closed` and `retains_ancestors_of_targets`
give ancestry preservation for the underlying graph and any graph with the
same marginal CI answers. These include every DAG in the equivalence
class. This is the order-zero part of Theorem 3.1.

`snap_zero(nodes, oracle, targets=...)` returns `retained` and
the induced partially marked `graph`. For `X → Y ← Z` with
an isolated `I` and target `X`, the regression verifies six
marginal queries and retains only `X`. In `U → A ← C → B ← V`
with targets `A,B`, two collider orientations put arrowheads at both
ends of the spurious `A–B` adjacency. This illustrates the
phenomenon in Appendix Figure 5. Higher rounds, including RFCI
checks at conditioning order two or higher, require separate
orientation and pruning arguments.
[Algorithms 1 and 3 and Theorem 3.1](https://raw.githubusercontent.com/mlresearch/v258/main/assets/schubert25a/schubert25a.pdf) ·
[Appendix Figure 5](https://raw.githubusercontent.com/mlresearch/v258/main/assets/schubert25a/schubert25a.pdf#page=14)

From the OCS checkout, build the two Lean modules. From the CGA
checkout, run the two marginal-round fixtures.

```sh
lake build +OpenCausalScience.Papers.SchubertEtAl2025.AncestralRestriction \
  +OpenCausalScience.Papers.SchubertEtAl2025.MarginalPruning
```

```sh
python -m pytest tests/python/test_schubert_discovery.py -k snap_zero
```

## Review history

| Reviewed (YYYY-MM-DD) | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-31 | AISTATS 2025 proceedings | SNAP(0), Algorithm 3 collider orientation and order-zero retention | not recorded | not recorded | [Order-zero retention and replay](#order-zero-retention) |
| 2027-01-01 | AISTATS 2025, PMLR 258 | Source comparison of Lemma 3.1, Algorithms 1 and 3 and Theorem 3.1 | `gpt-6.3-astra` | `persistent` | **Corrected.** Definition 2.1 is on PDF p. 2. The induced-graph statement needs a possibly ancestral set. The retention check covers the marginal round with exact independences. |
