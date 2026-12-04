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
clique picking. The results below address parts of the general counting and sampling algorithms.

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
