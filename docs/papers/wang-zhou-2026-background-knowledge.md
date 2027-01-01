# Wang and Zhou (2026), background knowledge in partial ancestral graphs

<!-- topic: Discovery -->

Tian-Zuo Wang and Zhi-Hua Zhou, *Complete Causal Structure Identification with Background Knowledge is NP-hard in the Presence of Latent Variables*, [arXiv:2612.24476v1](https://arxiv.org/abs/2612.24476v1), December 15, 2026. The [PDF](https://arxiv.org/pdf/2612.24476v1) used here has SHA-256 `df9c0f38f8845c8396a354f5dcfb991a464fef5bc1e8f6fc9ef9128fa6fbc53f`. Declarations below use the namespace `OpenCausalScience.Papers.WangZhou2026`.

## Tail-only background knowledge

[TailCompleteness.theorem3](../../OpenCausalScience/Papers/WangZhou2026/TailCompleteness.lean) proves the final argument of Appendix D.4. Given jointly consistent tail requests on original circles, a sound run and the terminal tests in `Closed`, the output displays exactly the invariant marks. Every remaining circle admits both a tail and an arrowhead, possibly in different MAGs. The reference graph fixes the separation relation. Undirected edges are allowed.

The proof uses the following results and hypotheses.

- [TailOnly](../../OpenCausalScience/Papers/WangZhou2026/TailOnly.lean) proves `run_sound`, `arrow_witness`, `tail_witness` and `exact_of_both`. The terminal tests use R12, R15(i) and R16(i). A run records initialization and a sequence of sound refinements.
- [LocalConflict](../../OpenCausalScience/Papers/WangZhou2026/LocalConflict.lean) proves the propagation and obstruction arguments of Lemmas 17–19, Lemma 23 and the endpoint conclusions of R12, R15 and R16. For every remaining circle, a tail witness in the original equivalence class suffices. It need not satisfy the new knowledge. `TailCompleteness.circleWitnesses` derives these witnesses from the input and refinement.
- [Reset.lemma29](../../OpenCausalScience/Papers/WangZhou2026/Reset.lean) constructs the component reset and proves consistency. It uses the arrowhead implication of Balance, a compatible tail witness at each original circle, the inducing-path criterion for maximality and the skeleton and minimal-collider-path criterion for MAG equivalence.
- [CliqueOrder.lemma33](../../OpenCausalScience/Papers/WangZhou2026/CliqueOrder.lean) gives a finite chordal completion argument for Appendix D.2. For symmetric irreflexive adjacency with chordality expressed by uncovered walks, the specified directions must belong to the graph, admit a topological ranking and satisfy the two triple restrictions. The proof constructs an acyclic orientation that preserves those directions and has no unshielded collider.

The remaining hypotheses of `TailCompleteness.theorem3` include the local transformation and tail compatibility of Lemma 32 and the simultaneous completion of Lemma 34. The intermediate compatibility predicate is abstract. Lemma 33 alone does not supply these results. Rule scheduling, the full closure argument, termination and polynomial runtime remain open here.

## Endpoint search

[EndpointSearch](../../OpenCausalScience/Papers/WangZhou2026/EndpointSearch.lean) proves `exact_union` and `exact_marks` for Lemma 16, equations (13) and (14). On consistent inputs, `singleton_iff_invariant` recovers the invariant-mark test of Algorithm 1. Under the clique condition and a duplicate-free catalog of all relevant cliques, `clique_search` bounds leaves by the product of the catalog sizes and attempts by this product times the number of rows processed.

The hypotheses require agreement, constructive completion, both realizations of each circle, exact local validity tests and preservation and restriction under local transformations. The input must cover the knowledge vertices and soundly incorporate the specified marks. Clique pruning additionally uses a common skeleton and the necessity in Lemma 24(i). The bounds count branches and attempts. Preprocessing and the cost of each transformation remain external.

## A single prescribed arrowhead

[Hypergraph](../../OpenCausalScience/Papers/WangZhou2026/Hypergraph.lean) proves the two-colorability equivalence for padding in `lemma13` and the independent-cover characterization in `independentCover_iff`. Under `LocalFacts` and `Changes`, `lemma15` and `theorem1` give a consistent witness and equate a possible remote arrowhead with two-colorability and a forced tail with its negation.

The marks and transformations are abstract. The hypotheses require the local implications, collider exclusions, ancestry and separation constraints, and the operations that realize the independent sets and change the two sinks. Instantiating these assumptions on the constructed MAGs, proving the reduction runs in polynomial time and deriving the complexity classes remain open. The singleton identification guarantees of Theorem 4 are also outside these checks.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | arXiv 2612.24476v1, 15 December 2026 | Source comparison of the endpoint algorithm and Appendix D.4 | `gpt-6.3-astra` | `persistent` | The tail-only conclusion uses compatible requests and terminal conditions. The conditional Lean results preserve the transformation and completion hypotheses. |
