# Frydenberg (1990), the chain graph Markov property

<!-- topic: Graphical Markov models -->

Morten Frydenberg, *The Chain Graph Markov Property*, Scandinavian Journal of Statistics 17(4), 333–353. The LWF separation test restricts the graph to the ancestral components of the query, marries parents of each component, drops directions and separates in the resulting undirected graph. [Andersson, Madigan and Perlman (1997), Appendix B](https://doi.org/10.1214/aos/1031833662) attribute the skeleton and minimal-complex criterion to [Frydenberg, Theorem 5.6](https://www.jstor.org/stable/4616181) for a restricted class of probability measures. Their Theorem B.1 gives the equivalence on product spaces in which every component has at least two points.

- [MoralSeparation.lean](../../OpenCausalScience/Papers/Frydenberg1990/MoralSeparation.lean) defines the reference test. `separated_eq_true_iff` relates its Boolean result to reachability in the ancestral moral graph after conditioning vertices are removed. For distinct nonadjacent vertices, `nonadjacent_rank_separator` constructs a separating set by conditioning on the other vertices no higher than the largest endpoint rank. Direct adjacency survives every conditioning set disjoint from the endpoints. These facts give `equal_separations_same_skeleton` for finite chain graphs.
- [MinimalComplex.lean](../../OpenCausalScience/Papers/Frydenberg1990/MinimalComplex.lean) represents an induced path of the form `a → c₁ — ⋯ — cₖ ← b`. `ofDAG_lines_eq_zero` and `ofDAG_zero_complex_iff` identify its DAG specialization with the unshielded collider used in the [Verma–Pearl characterization](verma-pearl-1990-dag-equivalence.md).

The proof of skeleton recovery uses disjoint query sets with nonempty endpoints. The general necessity of equal minimal complexes, sufficiency of the skeleton-and-complex criterion, and the equivalence between global and block-recursive probability statements remain open in Lean.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | Scand. J. Stat. 17 (1990) | Source comparison of Theorem 5.6 and LWF equivalence | `gpt-6.3-astra` | `persistent` | **Open.** Andersson et al. corroborate the skeleton and minimal-complex criterion. Recheck the precise probability-class restriction in Frydenberg's original text. |
