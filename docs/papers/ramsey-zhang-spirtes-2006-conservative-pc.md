# Ramsey, Zhang and Spirtes (2006), conservative PC

<!-- topic: Discovery -->

Ramsey, Zhang and Spirtes split faithfulness into adjacency-faithfulness and orientation-faithfulness. Their replacement for PC's step S3 orients an unshielded triple only when the separating sets found among subsets of the endpoints' adjacencies agree. [Implication 1](https://arxiv.org/pdf/1206.6843#page=2) · [Step S3' and e-patterns](https://arxiv.org/pdf/1206.6843#page=4) · [Theorem 1](https://arxiv.org/pdf/1206.6843#page=5)

## Theorem 1

The CI oracle is a Boolean table, and two assumptions on it are stated for pairs of single variables. `MarkovTable G table` declares every d-separation in $G$ an independence. `AdjacencyFaithful G table` declares adjacent variables dependent given every set avoiding both, as in Implication 1. The Markov condition is thus used in its global form. Deriving it from the local Markov property of a distribution is not part of these modules. The table need not satisfy anything else, so the results apply to tables that come from no distribution.

The algorithm is modelled step by step:

- **Step S2** is the adjacency search of the [Colombo–Maathuis companion](colombo-maathuis-2014-order-independent-pc.md). The pairs and candidate sets may come in any valid order, and the search runs either until its stopping rule holds or for at least $n - 1$ levels.
- **Step S3'** is `cpcDecision`. Its candidates are the sets $Y \subseteq \mathrm{ADJ}(P, A)$ or $Y \subseteq \mathrm{ADJ}(P, C)$, each counted once.
- **Step S4** is the least set of arrows closed under rules R1–R4 of Meek (1995). The rules that use an unshielded non-collider use only triples decided as non-colliders. R4 omits the adjacency between its apex and the middle vertex of the directed path, as in the [Meek companion](meek-1995-orientation.md); this only enlarges the closure.
- **The output** `cpcPattern` has the adjacencies of $P$, these arrows, and the triples marked as ambiguous. `Represents` follows the source's definition: same adjacencies, every arrow an edge of the DAG, and every unshielded collider of the DAG either oriented as a collider or marked.

[ConservativePC.lean](../../OpenCausalScience/Papers/RamseyEtAl2006/ConservativePC.lean) proves Theorem 1 under these assumptions. For every finite DAG, table and valid schedule, the e-pattern returned by CPC represents the true DAG. This holds with at least $n - 1$ levels (`cpc_represents_true_dag`), with the stopping rule of S2 (`cpc_represents_true_dag_with_stopping`), and with PC-stable as step S2 (`cpc_stable_represents_true_dag`). The proof has the structure of the source proof:

- S2 recovers the skeleton (`adjacency_search_correct`).
- In S3', the parent set of one endpoint is a candidate and separates the pair, so (a) and (b) introduce no error (`conservative_step_sound`).
- S4 adds only edges of the DAG (`orientation_sound`).

The general statements are in [PCStableOracle.lean](../../OpenCausalScience/Discovery/PCStableOracle.lean): `parent_dSeparation` (the parents of one endpoint d-separate a nonadjacent pair in both orders, using the symmetry `dConnected_symm`), `cpcPattern_represents` and `oriented_sound`.

The remarks after the theorem are checked as well. Arrows and unshielded non-colliders of the output belong to the true DAG (`Represents.arrow_sound`, `output_noncolliders_sound`). Under the standard faithfulness assumption, here an exact table, the patterns of CPC and PC are equal, step S4 included (`cpc_pattern_eq_pc_pattern_of_exact`). At the level of single triples, CPC leaves no triple ambiguous and orients a v-structure exactly where PC does (`cpc_agrees_with_pc_of_exact`). Faithfulness implies both assumptions of the theorem (`exact_implies_assumptions`).

## The non-transitive chain

[NonTransitiveChain.lean](../../OpenCausalScience/Papers/RamseyEtAl2006/NonTransitiveChain.lean) makes the example of Sections 2–3 concrete. $A$ and $C$ are binary and $B = b_1 + 2 b_2$ has four states. The bit $b_1$ equals $A$ with probability $3/4$, the bit $b_2$ is uniform and independent of $A$, and $C$ equals $b_2$ with probability $3/4$. All sixteen joint states have positive rational probability (`chainDistribution_positive`, `chainDistribution_normalized`).

`chainTable_iff_independent` evaluates `FiniteLaw.setIndependence` exactly on every query with distinct endpoints outside the conditioning set. Among those queries, the independences of the distribution are exactly $A \perp C$ and $A \perp C \mid B$. They satisfy the Markov condition and Adjacency-Faithfulness for $A \to B \to C$ (`chainTable_markov`, `chainTable_adjacencyFaithful`), but they are the exact d-separation table of no DAG (`chainTable_not_exact`).

The algorithms then behave as the source describes, for every valid schedule and at least two levels, in both PC-stable and the original search:

- Both searches return $A - B - C$ (`stableRun_skeleton_eq`, `liveRun_skeleton_eq`) and store the empty set for $(A, C)$ (`pc_stores_empty_set`).
- PC's rule orients $A \to B \leftarrow C$ (`stableRun_pc_orients_collider`, `liveRun_pc_orients_collider`), which is wrong for the chain (`chain_not_collider`).
- CPC finds the separating sets $\emptyset$ and $\{B\}$ and marks the triple. MPC leaves it ambiguous as well (`triple_ambiguous`).
- The CPC e-pattern has no arrows (`cpcPattern_no_arrows`) and represents $A \to B \to C$, $A \leftarrow B \to C$, $A \leftarrow B \leftarrow C$ and $A \to B \leftarrow C$ (`cpcPattern_represents_four`).
- The last of these DAGs is not d-separation equivalent to the other three (`collider_not_equivalent`).
- The CPC output represents the chain, while the PC output contains the arrow $C \to B$ and does not (`cpc_represents_chain_and_pc_does_not`). PC is therefore not correct under the Markov condition and Adjacency-Faithfulness.

## Differences from the source and open parts

The source does not say what S3' does when no candidate set separates the pair: (a) and (b) then both hold vacuously. Following Colombo and Maathuis, Lean marks such a triple as ambiguous. Under the assumptions of Theorem 1 the case does not arise, because a separating candidate always exists (`conservative_step_sound`). S3' takes "the graph resulting from step 1", which is read as the graph after S2. The theorem is proved for the population-level oracle only.

Several parts of the source are not formalized:

- the remark that statistical tests give asymptotic correctness;
- the completeness conjecture after Theorem 1, which the source states without proof;
- the removal of redundant markings;
- the simulations of Section 4.

[PC companion](spirtes-glymour-1991-pc.md) · [Meek orientation companion](meek-1995-orientation.md)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | UAI 2006, arXiv 1206.6843v1 | Source comparison of Implication 1, step S3′ and Theorem 1 | `gpt-6.3-astra` | `persistent` | The oracle result assumes Markov and adjacency-faithfulness. Disagreement about the center vertex gives an ambiguous triple. |
