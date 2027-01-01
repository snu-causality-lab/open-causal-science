# Zhang (2008), Causal Reasoning with Ancestral Graphs

<!-- topic: Graph equivalence -->

Jiji Zhang, *Causal Reasoning with Ancestral Graphs*, JMLR 9 (2008), 1437–1474. The check uses Definition 8, Lemma 9, Figure 6, and the proof in Appendix B of the journal version. [Journal article and PDF](https://www.jmlr.org/papers/v9/zhang08a.html)

## Visibility and inducing walks

An edge `A → B` in a MAG is visible when a vertex `C` nonadjacent to `B` has an edge into `A`, or has a collider path into `A` whose interior vertices are parents of `B`. In Lemma 9, an inducing path into `A` in the underlying DAG rules out such a witness when `A` is an ancestor of `B`.

Definition 8 on p. 1448 says “every vertex on the path.” Figure 6 and
the proof of Lemma 9 on p. 1466 use the interior vertices. For example,
`E → C ↔ A → B` with `C → B` gives a witness `E, C, A`. Replacing
`C → B` with `C ↔ B` leaves a MAG and removes that witness. In the
invariance example, the sentence on p. 1458 describes an edge leaving
`L`. Figure 3(a) and the explanation on p. 1460 give `S → L`, leaving
`S`. [Journal PDF](https://www.jmlr.org/papers/volume9/zhang08a/zhang08a.pdf)

Lean checks the concatenation argument for a finite mixed graph with an explicit no-selection projection interface. A projected arrow must preserve directed ancestry, and projected edge marks supply inducing witnesses that preserve arrowheads. The interface also requires that an inducing walk between distinct observed vertices implies adjacency in the projection. The proof combines the inducing pieces of the visibility witness with an inducing walk into `A`, making the witness vertex `C` adjacent to `B`.

| Statement | Lean declaration |
| --- | --- |
| A visible edge excludes an inducing walk into its source under the stated projection facts. | `visible_edge_excludes_inducing_walk_into_source` |
| Taking the bidirected edge as the inducing walk excludes a bidirected edge over the visible arrow in the underlying graph. | `visible_edge_excludes_bidirected_edge` |

The walk formulation allows repeated vertices and includes every path-shaped visibility witness in Figure 6. The projection interface is a mathematical premise of both declarations. [Lean source](../../OpenCausalScience/Papers/Zhang2008CausalReasoning/Visibility.lean)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-19 | [JMLR 9, pp. 1437–1474](https://www.jmlr.org/papers/v9/zhang08a.html) | Definition 8, Figure 6 and Lemma 9. The collider-path parent condition applies to interior vertices. A positive MAG and a one-edge negative control distinguish the parent condition from adjacency. | `gpt-6.2-sol` | `ultra` | [Visibility and inducing walks](#visibility-and-inducing-walks) |
| 2027-01-01 | JMLR 9 (2008), pp. 1437–1474 | Source comparison of Definition 8, Lemma 9, Figure 6 and Appendix B | `gpt-6.3-astra` | `persistent` | The visibility test uses a witness nonadjacent to the head. The inducing-path argument uses the representing DAG premise of the lemma. |
