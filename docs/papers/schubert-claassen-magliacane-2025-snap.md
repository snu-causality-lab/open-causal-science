# Schubert, Claassen and Magliacane (2025), Sequential Non-Ancestor Pruning

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)

### Lemma 3.1

On a possibly ancestral set, the induced CPDAG has the same adjacencies,
compelled arrows and reversible edges as the CPDAG of the induced DAG.
Lean uses Definition 2.1's interpretation of possible ancestry as directed
ancestry in some member of the Markov-equivalence class. The selected set
is possibly ancestral exactly when it is parent-closed in every member.
Vertices outside the selected set are isolated to keep the original labels.
[AISTATS 2025 proceedings](https://proceedings.mlr.press/v258/schubert25a.html) ·
[Definition 2.1](https://proceedings.mlr.press/v258/schubert25a/schubert25a.pdf#page=3) ·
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
same marginal CI answers. The graph condition is stronger than checking a
single fitted representative, since it covers all members of the DAG
equivalence class. This is the order-zero part of Theorem 3.1.

CGA's `snap_zero` uses these graphical operations as a prefilter. Higher
rounds require separate orientation and pruning results, including the
RFCI checks at conditioning order two or higher.
[Algorithms 1 and 3 and Theorem 3.1](https://raw.githubusercontent.com/mlresearch/v258/main/assets/schubert25a/schubert25a.pdf)

## Review history

| Reviewed (YYYY-MM-DD) | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-31 | AISTATS 2025 proceedings | SNAP(0), Algorithm 3 collider orientation and order-zero retention | not recorded | not recorded | `MarginalPruning.lean` and CGA tests against finite DAGs |
