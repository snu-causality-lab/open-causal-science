# Colombo and Maathuis (2014), order-independent PC

<!-- topic: Discovery -->

Colombo and Maathuis show that the sample version of PC depends on the order of the variables. They modify its adjacency search so that edge deletions within a level do not change the adjacency sets used at that level (PC-stable), and they decide v-structures from all separating sets in the adjacency sets of the endpoints (CPC- and MPC-stable). The checked source is the JMLR article, volume 15 (2014), pages 3921–3962; PDF page $k$ is journal page $3920 + k$. [Algorithm 3.2](https://jmlr.org/papers/volume15/colombo14a/colombo14a.pdf#page=6) · [Examples 1–2](https://jmlr.org/papers/volume15/colombo14a/colombo14a.pdf#page=9) · [Example 3](https://jmlr.org/papers/volume15/colombo14a/colombo14a.pdf#page=10) · [Theorems 2 and 3](https://jmlr.org/papers/volume15/colombo14a/colombo14a.pdf#page=12) · [Algorithm 4.1 and Example 4](https://jmlr.org/papers/volume15/colombo14a/colombo14a.pdf#page=13) · [Section 4.2 and Theorem 4](https://jmlr.org/papers/volume15/colombo14a/colombo14a.pdf#page=14) · [Theorem 5 and Example 5](https://jmlr.org/papers/volume15/colombo14a/colombo14a.pdf#page=15)

## Model

The sample version is modelled by a fixed Boolean table that answers every conditional-independence query $X_i \perp X_j \mid S$. The table need not come from a distribution or a graph, and it need not be symmetric. A `Schedule` fixes, for each level $\ell$ and each graph, the order of the ordered pairs and the order of the candidate sets. `Schedule.Valid` requires every ordered pair adjacent in that graph to be listed, and the candidate list for $(X_i, X_j)$ to contain exactly the sets $S \subseteq \mathrm{adj}(C, X_i) \setminus \{X_j\}$ with $|S| = \ell$. PC-stable (`stableRun`) takes $C$ to be the graph frozen at the start of the level, as in lines 5–7 of Algorithm 4.1. The original search (`liveRun`) takes the current graph, as in Algorithm 3.2. A pair is tested while its edge is present, and the first separating candidate is stored. A duplicate-free list of all variables induces a valid schedule that takes the pairs and the subsets in lexicographic order (`Schedule.ofOrder_valid`). Schedules are more general than variable orders: their orders may depend on the level and on the graph.

## Order-independent skeleton

[PCStable.lean](../../OpenCausalScience/Discovery/PCStable.lean) defines `stableSkeleton`, the graph after a given number of levels. It is defined without any order: at each level, an edge is removed when some candidate set for either ordered pair is declared separating. `stableRun_skeleton` proves that PC-stable produces this graph for every valid schedule after every level. `stableRun_skeleton_order_independent` is Theorem 3, for any table. The stopping rule of line 18 (`StopsAfter`) is evaluated on these order-free graphs. Once it holds, later levels change nothing (`stableRun_eq_of_stopsAfter`, `stableRun_stopped_eq`). [OrderIndependence.lean](../../OpenCausalScience/Papers/ColomboMaathuis2014/OrderIndependence.lean) restates the theorem with and without the stopping rule (`skeleton_order_independent`, `stopped_skeleton_order_independent`).

The stored separating sets are not order-independent, and no such invariance is claimed. In the oracle setting of Example 2, PC-stable stores $\{X_2\}$ for $(X_1, X_4)$ with one order and $\{X_3\}$ with another (`stable_sepset_order_dependent`). Two facts about them are order-free: whether a pair has a stored set, and the size of that set. The removal happens at an order-free level, and the stored set is a separating candidate of that level's size (`sepset_size_order_independent`). `stableRun_sepset` and `liveRun_sepset` describe the stored sets: a removed pair has one, of the size of the level of its removal, declared separating by the table.

## Decisions on v-structures

[PCStableTriples.lean](../../OpenCausalScience/Discovery/PCStableTriples.lean) follows Section 4.2. For an unshielded triple $(X_i, X_j, X_k)$ of a graph $C$, the candidates are the sets $Y \subseteq \mathrm{adj}(C, X_i)$ or $Y \subseteq \mathrm{adj}(C, X_k)$. Each set is counted once, and the separating sets are those that the table declares separating.

- `cpcDecision`: the triple is unambiguous when at least one separating set exists and $X_j$ lies in all of them or in none. It is a v-structure when $X_j$ lies in none.
- `mpcDecision`: the triple is unambiguous when at least one separating set exists and $X_j$ lies in other than exactly half of them. It is a v-structure when $X_j$ lies in fewer than half.

The two decisions do not depend on the enumeration of the candidates:

- `cpc_order_independent`: every enumeration gives the same CPC decision.
- `mpc_order_independent`: every duplicate-free enumeration gives the same MPC decision.

With Theorem 3, this gives Theorem 5. Two valid schedules give the same unshielded triples and the same decisions (`vStructure_decisions_order_independent`). The comparison in Section 4.2 holds as well: MPC agrees with CPC on every triple that CPC decides (`mpc_agrees_where_cpc_decides`). The collider rule of PC itself, `pcCollider`, reads the stored set and can depend on the order (Example 2 below).

## Oracle version

[PCStableOracle.lean](../../OpenCausalScience/Discovery/PCStableOracle.lean) uses the exact table of the [PC companion](spirtes-glymour-1991-pc.md): it agrees with d-separation in a DAG $G$ for distinct endpoints outside the conditioning set. The results below hold for every valid schedule and at least $n - 1$ levels:

- Both PC-stable and the original search return the skeleton of $G$, more generally under the two assumptions of the [conservative PC companion](ramsey-zhang-spirtes-2006-conservative-pc.md) (`stableRun_skeleton_eq_skeletonOf`, `liveRun_skeleton_eq_skeletonOf`).
- The collider rule with the stored sets finds exactly the unshielded colliders of $G$ (`stableRun_pcCollider_iff`, `liveRun_pcCollider_iff`).
- Every unshielded triple is unambiguous for CPC and MPC, and it is decided as a v-structure exactly when it is an unshielded collider. This is Spirtes et al., Lemma 5.1.3, as used in the proof of Theorem 4 (`cpcDecision_ne_ambiguous_of_exact`, `cpcDecision_vStructure_iff_of_exact`).

These results give the skeleton and v-structure parts of Theorems 2 and 4 (`oracle_skeleton_and_colliders`, `oracle_skeleton_and_colliders_with_stopping`, `oracle_triple_decisions`). With rules R1–R4 restricted to unambiguous non-colliders, the CPC pattern then equals the PC pattern (`stableRun_cpcPattern_eq_pcPattern`). That pattern represents $G$ in the sense of the [conservative PC companion](ramsey-zhang-spirtes-2006-conservative-pc.md): its arrows are edges of $G$ (`stableRun_pcPattern_represents`).

## Examples 1, 2, 4 and 5

[Examples.lean](../../OpenCausalScience/Papers/ColomboMaathuis2014/Examples.lean) recomputes the examples by kernel evaluation, with $X_1, \dots, X_5$ as vertices $0, \dots, 4$. The oracle table is the executable d-separation test of the DAGs in Figures 2(a) and 3(a), which is exact (`dSeparationTable_exact`). The sample tables add the erroneous judgment of each example. Each order is turned into a schedule by `Schedule.ofOrder`.

- **Example 1.** The original search returns Figure 2(b) with $\mathrm{order}_1(V)$ (`example1_order1`) and Figure 2(c) with $\mathrm{order}_2(V)$ (`example1_order2`), so its skeleton depends on the order (`live_skeleton_order_dependent`).
- **Example 4.** PC-stable returns Figure 2(b) for every valid schedule (`example4_stable_skeleton`).
- **Example 2, oracle table.** The stored sets for $(X_1, X_4)$ depend on the order, for both searches (`example2_oracle_sepsets`). The v-structure $X_1 \to X_5 \leftarrow X_4$ is found for every valid schedule (`example2_oracle_vStructure`).
- **Example 2, sample table.** The stored set for $(X_1, X_3)$ is $\{X_4\}$ or $\{X_2\}$ (`example2_sample_sepsets`). The collider rule therefore orients $X_1 \to X_2 \leftarrow X_3$ for $\mathrm{order}_5(V)$ and not for $\mathrm{order}_6(V)$, in both searches (`example2_collider_order_dependent`). The DAG has no such collider (`figure3a_not_collider`).
- **Example 5.** On the order-free skeleton, the separating sets of $(X_1, X_3)$ are $\{X_2\}$, $\{X_4\}$ and $\{X_2, X_4\}$. CPC marks the triple as ambiguous, and MPC decides that it is not a v-structure (`example5_decisions`). Both decisions hold for every valid schedule and every enumeration of the candidates, duplicate-free for MPC (`example5_every_schedule`).

Two tables on the path $0 - 1 - 2$ show where the hypotheses enter. When $\emptyset$ and $\{1\}$ separate $0$ and $2$, MPC calls the triple ambiguous, but the list $[\emptyset, \{1\}, \{1\}]$ makes it a non-collider, so MPC needs each candidate set to be counted once (`mpc_needs_duplicate_free`). A table that is not symmetric in the endpoints gives the triples $(x, m, y)$ and $(y, m, x)$ different CPC decisions (`decision_needs_symmetry`). With a symmetric table they agree (`cpcDecision_swap`, `mpcDecision_swap`).

## Not formalized

Steps 2–3 are formalized only as far as the [conservative PC companion](ramsey-zhang-spirtes-2006-conservative-pc.md) needs them. The orientation rules in Step 3 are modelled as a closure of R1–R4 that is proved sound. Several parts of the source are not formalized:

- the CPDAG conclusions of Theorems 2, 4 and 6, which need the completeness of the orientation rules (Meek 1995; Andersson et al. 1997);
- Example 3 and the orientation rules of Section 4.3: bi-directed edges, list-based rules, and Theorems 6 and 7;
- the FCI-type algorithms of Section 4.4 and the high-dimensional consistency of Section 4.5;
- statistical tests: the table is fixed.

[Meek orientation companion](meek-1995-orientation.md)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | JMLR 15 (2014) | Source comparison of Algorithms 3.2 and 4.1, §4.2 | `gpt-6.3-astra` | `persistent` | PC-stable freezes the candidate adjacencies for an entire depth. Collider decisions and later orientations need their own order conditions. |
