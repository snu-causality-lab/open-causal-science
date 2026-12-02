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

This formalizes the graph statement. The interpretation using a marginal
observational distribution, Figure 1's truncated orientation examples and
the end-to-end SNAP guarantees remain separate.
