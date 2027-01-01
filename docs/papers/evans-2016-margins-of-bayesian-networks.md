# Evans (2016), graphs for margins of Bayesian networks

<!-- topic: Graphical Markov models -->

[Paper index](../paper-checks.md)

An mDAG has directed edges and a simplicial complex of bidirected faces.
The latent projection $\mathrm{p}(G, V)$ turns each directed path
through the projected-out vertices $U$ into an edge and each set with a
hidden common cause into a face. Proposition 4.9 and Theorem 4.10 give
the graph properties of this operation. Theorem 4.13 states that DAGs
with the same mDAG latent projection have the same marginal model. The
article appeared in the Scandinavian Journal of Statistics 43(3),
625–648, [doi:10.1111/sjos.12194](https://doi.org/10.1111/sjos.12194).
The statements were checked against arXiv:1408.1809v2 (21 August 2015).
[§4, pp. 11–15](https://arxiv.org/pdf/1408.1809v2#page=11)

## mDAGs and latent projection

[MarginalizedDAG.lean](../../OpenCausalScience/Papers/Evans2016/MarginalizedDAG.lean)
states Definitions 4.1–4.4, 4.6 and 4.8 on the vertices `Fin n`. Each
mDAG carries a Boolean vertex mask. `G.project keep` keeps the vertices
of `G` that satisfy `keep` and projects out the other vertices of `G`.
When `keep` lies inside the vertex set, this is $\mathrm{p}(G, V)$.
Projections therefore compose without changing the vertex type. Edges
and faces are propositions, and a rank function witnesses acyclicity.
`MDAG.ext'` gives equality from equal vertices, edges and faces.

A projected face must be nonempty, as Definition 4.1 requires of every
face. For the empty set, the hidden common cause condition holds
whenever $U$ is nonempty. `projectedFace_complex` proves the remark
after Definition 4.6 that the projected faces form a simplicial complex.
Definition 4.4(ii) places the vertices of $\pi_b$ in $U \cup \{w\}$.
The path meant is $\pi_w$, and `Reaches` uses the path to $w$.
[Definitions 4.4 and 4.6, pp. 12–13](https://arxiv.org/pdf/1408.1809v2#page=12)

## Proposition 4.9 and Theorem 4.10

[LatentProjection.lean](../../OpenCausalScience/Papers/Evans2016/LatentProjection.lean)
proves these statements for every finite mDAG.

| Declaration | Conclusion |
| --- | --- |
| `project_subgraph` | Proposition 4.9(a): a subgraph projects to a subgraph, for any retained set. |
| `project_canonical` | Proposition 4.9(b): $\mathrm{p}(\bar G, V) = G$. |
| `project_ancestral` | Proposition 4.9(c): projection onto an ancestral set gives the induced subgraph. |
| `latentPath_project_iff`, `hiddenCommonCause_project_iff` | Lemma A.1(a) and (b). Part (b) assumes that the set $W$ is nonempty. |
| `project_project` | `(G.project K).project V = G.project (K ∩ V)` for any `K` and `V`. |
| `project_order` | Theorem 4.10 as printed: $\mathrm{p}(G, V) = \mathrm{p}(\mathrm{p}(G, V \cup U_1), V) = \mathrm{p}(\mathrm{p}(G, V \cup U_2), V)$. |
| `project_comm` | Projections onto two retained sets commute. |

The canonical DAG lives on `Fin (n + k)`, and the `i`-th facet becomes
the vertex `Fin.natAdd n i`. `ListsFacets G facets` assumes that
`facets` lists every nontrivial facet of `G` exactly once. The
conclusion compares the projection with `G.lift k`, which is `G` on the
first `n` vertices with the facet vertices absent.
`project_canonical_of_cover` accepts any list of faces that covers
every face with two or more vertices. `exists_facet_superset` shows
that every face lies in a facet.

The Lean form of Theorem 4.10 assumes neither disjointness nor that the
retained sets lie inside the vertex set. Lemma A.1(b) needs a nonempty
$W$. If $U_1$ is empty and $U_2$ is not, then every singleton in $U_2$
is a hidden common cause of the empty set in $G$. In the intermediate
projection, no face lies inside $U_1$.
[Proposition 4.9 and Theorem 4.10, p. 14](https://arxiv.org/pdf/1408.1809v2#page=14) · [Appendix A.1, pp. 31–32](https://arxiv.org/pdf/1408.1809v2#page=31)

## Latent projections of DAGs

[DAGProjection.lean](../../OpenCausalScience/Papers/Evans2016/DAGProjection.lean)
treats a DAG `D` as the mDAG `ofDAG D` with singleton faces.
`face_project_ofDAG_iff` proves the remark after Definition 4.4. A
nonempty set $W$ of retained vertices is a face of the projection
exactly when it is a singleton or one unobserved vertex reaches every
member of $W$ by a directed path through unobserved vertices. The
remark leaves the singleton case implicit.
`bidirected_project_ofDAG_iff` recovers Verma's bidirected edges from
§6.1 as the two-vertex faces. A bounded search decides directed paths
through $U$, so `decide` evaluates the edges and faces of these
projections. `project_ofDAG_eq_ofArrows` reduces the equality of a
projection and a drawn mDAG to finitely many such evaluations.
[Remark after Definition 4.4, p. 12](https://arxiv.org/pdf/1408.1809v2#page=12) · [§6.1, p. 21](https://arxiv.org/pdf/1408.1809v2#page=21)

## Figure 6 and Examples 4.5 and 4.7

[Figure6.lean](../../OpenCausalScience/Papers/Evans2016/Figure6.lean)
encodes the seven-vertex DAG of Figure 6(a). Paper vertex $k$ is the
index $k - 1$. `figure6b_projection`, `figure6c_projection` and
`figure6d_projection` evaluate the projections onto
$\{1, 3, 4, 5, 6, 7\}$, $\{2, 3, 4, 5, 6, 7\}$ and
$\{3, 4, 5, 6, 7\}$. Each equals the drawn mDAG. `drawn_facets` checks
the facets $\{5, 6\}$, $\{2, 3, 4\}$ and $\{3, 4, 5, 6\}$.
`figure6_projection_order` applies `project_project_of_subset` to
obtain (d) from (b) and from (c), as in the illustration of Theorem
4.10. `example45_dag` and `example45_mdag` check the two hidden common
causes of Example 4.5.
[Figure 6 and Examples 4.5 and 4.7, pp. 12–13](https://arxiv.org/pdf/1408.1809v2#page=12)

## Example 6.6 and Figure 12

[Figure12.lean](../../OpenCausalScience/Papers/Evans2016/Figure12.lean)
compares two latent DAGs over the observed vertices 1, 2 and 3, stored
as indices 0, 1 and 2. In `oneLatent`, one latent vertex has all three
as children. In `threeLatents`, three latent vertices have the
children $\{1, 2\}$, $\{2, 3\}$ and $\{1, 3\}$. `oneLatent_eq_canonical`
and `threeLatents_eq_canonical` identify the two DAGs with the
canonical DAGs of `threeWay`, with facet $\{1, 2, 3\}$, and of
`pairwise`, with the three pairs as facets. `oneLatent_projection` and
`threeLatents_projection` then follow from the general
`project_canonical`, using `threeWay_listsFacets` and
`pairwise_listsFacets`.

`same_admg` and `admg_is_triangle` show that both mDAGs give the
ADMG with no directed edges and the bidirected triangle.
`threeWay_ne_pairwise` separates the mDAGs by the face $\{1, 2, 3\}$.
`projections_same_triangle`, `oneLatent_projection_three_way` and
`threeLatents_projection_no_three_way` evaluate both projections
directly, independently of Proposition 4.9(b). `eq_of_sameADMG` proves
that an edge complex, an mDAG whose faces have at most two vertices, is
determined by its ADMG. `edgeComplex_eq_pairwise` concludes that
Figure 12(b) is the only edge complex with this ADMG. This matches the
paper's remark that Verma's ADMG projection represents both models by
Figure 12(b).

The statistical difference is not formalized. According to the paper,
the model of Figure 12(a) is saturated. For binary observed variables,
Figure 12(b) cannot give
$P(X_1 = X_2 = X_3 = 1) = P(X_1 = X_2 = X_3 = 0) = 1/2$. The paper
cites Fritz (2012) for this constraint.
[Example 6.6 and Figure 12, pp. 21–22](https://arxiv.org/pdf/1408.1809v2#page=21)

## Lemmas 4.11 and 4.12

[Exogenization.lean](../../OpenCausalScience/Papers/Evans2016/Exogenization.lean)
proves the graph steps in the proof of Theorem 4.13. `exogenize G u`
joins the parents of `u` to its children and deletes the edges into
`u`, as in Definition 3.6. `project_exogenize` proves Lemma 4.11 for
any mDAG and any retained set that excludes `u`.
`project_exogenize_ofDAG` is the printed DAG case, with $V$ the
vertices other than $u$. `project_remove_exogenous` proves Lemma 4.12.
An exogenous projected-out vertex $w$ has no parents, and $\{w\}$ is a
facet. It can be deleted when it has at most one child or when its
children are children of another projected-out vertex $u \neq w$. The
lemma leaves $u \neq w$ implicit, and the proof of Theorem 4.13 says
"some other $u$". With $u = w$ allowed, the second condition would hold
for every exogenous $w$.
[Definition 3.6, p. 9](https://arxiv.org/pdf/1408.1809v2#page=9) · [Lemmas 4.11 and 4.12, p. 15](https://arxiv.org/pdf/1408.1809v2#page=15)

## What remains open

Theorem 4.13 is not formalized. Lemmas 3.7–3.9, which supply its
probabilistic steps, are also open. The marginal Markov property and
Propositions 5.2 and 5.4 in §5 remain open. In §6, Propositions 6.1, 6.5
and 6.8, Lemma 6.7 and Corollary 6.9 remain open. The causal results of
§7, Propositions 7.3–7.5, also remain open.

[Hu and Evans (2020)](hu-evans-2020-admg-to-mag.md) convert ADMGs to
MAGs. [Tian and Pearl (2002)](tian-pearl-2002-verma-constraints.md)
derive equality constraints in models with hidden common causes.
[Richardson (2003)](richardson-2003-ordered-local-markov.md) gives
Markov properties for ADMGs.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-19 | [arXiv:1408.1809v2](https://arxiv.org/abs/1408.1809v2) | Proposition 4.9 and Figure 12. Checked the equal pairwise projection and reviewed the exclusion of the fair all-equal binary law by the model with three independent pairwise latent sources. | `gpt-6.2-sol` | `ultra` | [Lean graph comparison](#example-66-and-figure-12) · [Probability claim in the source](https://arxiv.org/pdf/1408.1809v2#page=21) |
| 2027-01-01 | arXiv 1408.1809v2 and SJOS 43 | Source comparison of Proposition 4.9, Theorem 4.10 and Figure 12 | `gpt-6.3-astra` | `persistent` | The mDAG projection retains higher-order bidirected faces. A pairwise projection can lose that information. |
