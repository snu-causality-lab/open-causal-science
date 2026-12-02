# Claassen and Bucur (2022), Greedy PAG Search

<!-- topic: Discovery -->

[UAI 2022, Greedy equivalence search in the presence of latent confounders](https://proceedings.mlr.press/v180/claassen22a.html)

## The ordered triples in Figure 1

Definition 2 starts with unshielded triples, then uses earlier collider and noncollider triples to derive new orders. In Figure 1, the collider `A–B–C` and the noncollider `A–B–E` supply order 1 for `B–C–E`. That noncollider and the collider `B–C–D` then supply order 2 for `C–D–E`. [Definition 2, Figure 1, and Table 1, p. 445](https://proceedings.mlr.press/v180/claassen22a/claassen22a.pdf#page=3)

[OrderedTriples.lean](../../OpenCausalScience/Papers/ClaassenBucur2022/OrderedTriples.lean) uses the shared endpoint-marked graph. Its cumulative recursion considers either choice of first endpoint. For every finite input, `ordered_succ_iff` relates a successful round to the earlier-round and extension conditions, and `ordered_mono` preserves triples across later rounds. `Figure1.table_one` checks the exact published collider and noncollider lists and finds no further triples in the next round.

The equivalence with discriminating paths in Lemma 2, the worklist and complexity analysis of Algorithm 1, and the completed-PAG guarantee in Lemma 4 remain open here. The baseline neighbor operators and the greedy search are separate targets. [Algorithms 1–3 and Section 4.1, pp. 446–448](https://proceedings.mlr.press/v180/claassen22a/claassen22a.pdf#page=4)
