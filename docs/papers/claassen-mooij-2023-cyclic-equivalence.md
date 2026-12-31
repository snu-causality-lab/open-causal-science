# Claassen and Mooij (2023), Markov equivalence in cyclic directed graphs

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)
· [UAI 2023 proceedings](https://proceedings.mlr.press/v216/claassen23a.html)
· [Corrected edition, arXiv:2309.03092v1](https://arxiv.org/abs/2309.03092v1)
· [Authors' correction notice](https://staff.science.uva.nl/j.m.mooij/publications.html)

The verified edition is the September 2023 PDF with SHA-256
`ce548787b3420c22e13bc1dfe25102815754aea2d768e0650840d2e6bb0b0edc`.
The original proceedings PDF has SHA-256
`7eb73e051bb36f6f97a773438b96c4f31c743db6578977ac073b94430e471488`.
The paper treats labelled directed graphs that may contain cycles. Its
equivalence criterion uses the ordinary d-separation model.

## CMAG edges in Lemma 3

[CMAGSkeleton.lean](../../OpenCausalScience/Papers/ClaassenMooij2023/CMAGSkeleton.lean)
uses the insertions of Algorithm 1. For each vertex, form the group
consisting of that vertex and its parents in the same strongly connected
component. Distinct members of the group receive a line. Every remaining
parent receives an arrow into each member of the group.

`cmag_adjacent_iff_adjacent_or_virtual` shows that an edge is emitted
between distinct vertices exactly when they were adjacent in the input or
have a common child that reaches at least one of them. A shared child
accounts for each new edge. The mutual-ancestry test determines whether
the insertion is a line or an arrow. `emitted_arrow_ancestry` proves
forward ancestry and excludes reverse ancestry. `emitted_line_ancestry`
proves ancestry in both directions. This checks Definition 2 and Lemma 3
at the level of the insertion rule. The general connection between
virtual adjacency and inseparability under all conditioning sets remains
separate. [Definition 2](https://arxiv.org/pdf/2309.03092v1#page=3)
· [Algorithm 1 and Lemma 3](https://arxiv.org/pdf/2309.03092v1#page=7)

## Finding u-structure entries in Lemma 2

[UncoveredPaths.lean](../../OpenCausalScience/Papers/ClaassenMooij2023/UncoveredPaths.lean)
proves `restricted_reach_iff_uncovered`. A walk through a permitted
vertex set gives an uncovered path through the same set. The proof
takes a suffix when the current starting vertex already occurs, and
shortcuts to a later neighbor to remove chords. This formulation
treats adjacency as a relation and applies to directed adjacency as
well when chords are interpreted in the forward direction.

`reachable_iff_uncovered_through_entry` specializes the result to an
entering arc and a fixed nonadjacent exit. Keep the entry vertex, the
exit, and vertices of the component that are nonadjacent to the source.
The resulting uncovered path has the specified first arc. This proves
the graph-search step of Lemma 2 given the stated restrictions on the
entry and exit. A CMAG supplies the component and the orientations on
the entering and leaving adjacencies.
[Lemma 2](https://arxiv.org/pdf/2309.03092v1#page=6)
· [Supplement proof](https://arxiv.org/pdf/2309.03092v1#page=13)

## Corrected Theorem 1 and Algorithm 2

The corrected rule (iv) compares the ancestry of the middle vertices
of two triples with the same endpoints. Its first triple can be any
virtual collider triple, including one derived from a u-structure.
The second must be a dashed-underlined virtual v-structure. The
proceedings allowed any virtual collider triple in both positions. The
corrected Algorithm 2 also tests whether the prospective arrow target
descends from a regular v-structure with the same endpoints.
[Corrected theorem](https://arxiv.org/pdf/2309.03092v1#page=6)
· [Corrected Algorithm 2](https://arxiv.org/pdf/2309.03092v1#page=8)
· [Authors' MATLAB implementation](https://github.com/tomc-ghub/CET_uai2023/blob/0bc4ee48dab3e7285a5235dd60f77e9f4867d4ec/cg_to_cpag_new.m)

CGA represents the dashed underlines alongside the endpoint topology.
Its independent d-separation comparisons use the directed arcs of the
input, where each orientation of an edge on a directed two-cycle is
available separately. The Lean results here concern the specific graph
lemmas and examples. The full Theorems 1 and 2, including d-separation
completeness of the CPAG construction, remain open in OCS.

## Published examples

[Examples.lean](../../OpenCausalScience/Papers/ClaassenMooij2023/Examples.lean)
checks that conditioning on `C` in Figure 1 opens the relation between
`A` and `B`, while conditioning on `C,D` separates them in both
representatives. It also exhibits the virtual `A,D` adjacency in the
left graph. In Figure 2 it checks the uncovered path `A,D,F,B` in the
CMAG skeleton. In Figure 3 it verifies the insertion of `D → E` and
the absence of reverse ancestry by closure of the second cycle.
[Figure 1](https://arxiv.org/pdf/2309.03092v1#page=2)
· [Figure 2](https://arxiv.org/pdf/2309.03092v1#page=4)
· [Figure 3](https://arxiv.org/pdf/2309.03092v1#page=6)

## Review history

| Reviewed (YYYY-MM-DD) | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-31 | UAI proceedings and arXiv:2309.03092v1 | Compared Theorem 1(iv) and Algorithm 2. Checked the graph-search and edge-insertion steps in Lemmas 2–3 and Figures 1–3. | not recorded | not recorded | Lean modules and CGA figure regressions |
