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
clique picking. The general counting recurrence, the bijection from
discrete sampling ranks to DAGs, and the complexity bound remain
open here.
