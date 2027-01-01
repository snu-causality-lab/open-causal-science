# Wienöbst, Bannach and Liśkiewicz (2023), counting and sampling Markov equivalent DAGs

<!-- topic: Graph equivalence -->

[Paper index](../paper-checks.md)

The clique-picking algorithm counts distinct DAGs represented by a
CPDAG. The sampling algorithm uses these counts to draw a DAG uniformly.
The six-vertex chordal component in Examples 4 and 5 has 54 DAGs.
[JMLR 2023, Examples 4–5](https://www.jmlr.org/papers/volume24/22-0495/22-0495.pdf#page=25)

## Independent enumeration of Example 4

[Example4.lean](../../OpenCausalScience/Papers/WienobstEtAl2023/Example4.lean)
orients the paper's skeleton by each vertex order, drops orientations
with unshielded colliders, and counts distinct directed edge lists.
`example4_count` checks the resulting count of 54. The
`path_order_multiplicities` check gives a three-vertex path with
three distinct DAGs and order multiplicities 1, 2 and 1. Uniform
topological orders therefore weight its DAGs differently.

The finite enumeration checks the published count independently of
clique picking. The results below address parts of the general
counting and sampling algorithms.

## Forbidden prefixes and sampling ranks

[ForbiddenPrefixes.lean](../../OpenCausalScience/Papers/WienobstEtAl2023/ForbiddenPrefixes.lean)
proves the decomposition at the first forbidden prefix when the
forbidden sets are ordered by size. Earlier forbidden prefixes
can be tested entirely inside that first prefix. Distinct first
violations therefore give disjoint classes. `cut_glue` and `glue_cut`
give the bijection between each first-forbidden class and the permitted
prefix orders paired with permutations of the clique complement.

[SourceClique.lean](../../OpenCausalScience/Papers/WienobstEtAl2023/SourceClique.lean)
proves that reordering a source clique preserves the entire DAG
skeleton and unshielded collider set. The clique has no incoming
arrows from outside it, as when it is a topological prefix.

[RankSampling.lean](../../OpenCausalScience/Papers/WienobstEtAl2023/RankSampling.lean)
proves mutually inverse rank and choice maps for recursive disjoint
alternatives and independent products. Each represented choice has a
unique rank, so drawing a uniform integer gives uniform choices.
Identifying these choices bijectively with the DAGs of an arbitrary
CPDAG still requires the clique-branch partition and the complete
count of permutations avoiding forbidden prefixes.

## Interventional component product

For a valid $\mathcal I$-essential graph under a conservative target
family, Proposition 4 cites Hauser and Bühlmann (2012) for the chordal
undirected component decomposition. Each DAG is assembled from independent
acyclic moral orientations of the components and the fixed arrows. The
product formula preceding Theorem 5 multiplies the numbers of such
orientations. Theorem 5 states polynomial-time counting and linear-time
uniform sampling after preprocessing. [Proposition 4](https://www.jmlr.org/papers/volume24/22-0495/22-0495.pdf#page=8) · [Theorem 5](https://www.jmlr.org/papers/volume24/22-0495/22-0495.pdf#page=9)

[InterventionalComponentProduct.lean](../../OpenCausalScience/Papers/WienobstEtAl2023/InterventionalComponentProduct.lean)
proves the product count for distinct DAG extensions given the
independent assembly, completeness, and restriction inverse supplied
by Proposition 4. This uses the assumptions explicitly, including
distinct local orientation lists. The Lean result covers that product
step. The validity characterization for arbitrary partially directed
graphs, the full clique-picking algorithm and its time and sampling
guarantees remain open here.

The finite replay uses the CPDAG $0-1-2$ plus $3-4$, with observation and
an ideal singleton intervention at $0$. It independently enumerates
distinct collider-free DAGs and groups them by the parent set of $0$.
The six DAGs produce these two outcomes. Singleton components contribute
one and are omitted from the factor column.

| Parents of $0$ | Remaining lines | AMO product | DAGs | Entropy input |
| --- | --- | --- | --- | --- |
| $\varnothing$ | $3-4$ | $2$ | 2 | $1/3$ |
| $\{1\}$ | $1-2$, $3-4$ | $2\cdot 2$ | 4 | $2/3$ |

The largest block is four. The block counts and masses are the inputs
to the He–Geng minimax and maximum-entropy criteria for this target.
[He–Geng singleton criteria](he-geng-2008-active-learning.md)
[Lean replay](../../replay/ActiveVerificationAndComponentProduct.lean) ·
[Expected output](../../replay/fixtures/active-verification-and-component-product.json)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | JMLR 24 (2023), manuscript 22-0495 | Source comparison of Examples 4–5 and the clique-picking count | `gpt-6.3-astra` | `persistent` | The worked count is 54 distinct DAGs. Duplicate vertex orders are irrelevant to that count. |
