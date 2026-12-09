# Mooij and Claassen (2020), constraint-based causal discovery with cycles

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)

The shared Lean model implements the σ-open walk test for finite
directed mixed graphs. It computes strongly connected components by mutual directed
ancestry and decides whether a σ-open walk exists. The search handles
conditioned endpoints, collider ancestors, and the exception for tails
pointing within the strongly connected component of a conditioned
noncollider. [UAI 2020 proceedings](https://proceedings.mlr.press/v124/m-mooij20a.html) ·
[Supplement, Definition 8](https://proceedings.mlr.press/v124/m-mooij20a/m-mooij20a-supp.pdf#page=11) ·
[SigmaSeparation.lean](../../OpenCausalScience/Graph/SigmaSeparation.lean)

The supplement gives the blocking rules for walks, then uses the word
“paths” in its separation sentence. Its §A.1.1 distinguishes a path by
having no repeated vertex. The Lean search follows the walk convention.
It can revisit a vertex with a different arrival state. In the graph with
$X\leftrightarrow V$, $V\leftrightarrow Y$, $V\to W$ and $W\to V$,
the walk $X\leftrightarrow V\to W\to V\leftrightarrow Y$ is blocked
given the empty set because the second occurrence of $V$ is a collider.
The Lean theorem proves correctness against the walk criterion.
Deriving a vertex-simple σ-open path from a σ-open walk is a separate
statement, given by Proposition 3.3.6 in Forré and Mooij's lecture notes.
[Supplement, §A.1.1 and Definition 8](https://proceedings.mlr.press/v124/m-mooij20a/m-mooij20a-supp.pdf#page=11)
· [Forré and Mooij, Proposition 3.3.6](https://staff.fnwi.uva.nl/j.m.mooij/articles/causality_lecture_notes_2025.pdf#page=92)

## The acyclic equality

`sigma_separated_eq_of_singleton_scc` proves that the two separation
checkers agree on every finite loop-free mixed graph with singleton directed
strongly connected components, for disjoint, unconditioned endpoint sets.
A conditioned noncollider can only pass the σ rule through a tail within
its own component. On a loop-free graph with singleton components this
is impossible. The Lean proof projects each σ-open walk to an ordinary
open walk and lifts each ordinary open walk by retaining its preceding
vertex. This proves the acyclic equality
$\mathrm{IM}_\sigma(G')=\mathrm{IM}_d(G')$ in Proposition 2.
[SigmaSeparationAcyclic.lean](../../OpenCausalScience/Graph/SigmaSeparationAcyclic.lean) ·
[UAI 2020 proceedings, Proposition 2](https://proceedings.mlr.press/v124/m-mooij20a/m-mooij20a.pdf#page=4)

## Figure 2

The first three panels are represented in Lean. The cyclic input has a
four-vertex strongly connected component `{X3, X4, X5, X6}` and six
singleton components. Both displayed acyclifications have only singleton
components. The edge check covers adjacency within the original component,
copying directed arrows into their target component, and copying
bidirected incidence to all members of the components at its endpoints.
[Definition 3 and Proposition 2](https://proceedings.mlr.press/v124/m-mooij20a/m-mooij20a.pdf#page=4) ·
[Figure 2](https://proceedings.mlr.press/v124/m-mooij20a/m-mooij20a.pdf#page=5) ·
[Figure2.lean](../../OpenCausalScience/Papers/MooijClaassen2020/Figure2.lean)

On eleven named singleton queries, σ-separation in the cyclic input agrees
with d-separation in both acyclic panels. For example, conditioning on
`{X3, X4, X5}` d-separates `X1` and `X6` in the cyclic input under the
ordinary open-walk criterion. The same conditioning set leaves them
σ-connected in the cyclic input and d-connected in both acyclic panels.

The general transfer from a cyclic graph to an acyclification, and the
FCI output and orientation guarantees, remain open in Lean.
