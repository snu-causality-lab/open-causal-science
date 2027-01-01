# Hu and Evans (2020), ADMG to MAG conversion

<!-- topic: Graph equivalence -->

[Paper index](../paper-checks.md)

Algorithm 2 builds the directed edges of an equivalent MAG from the
tails of singleton heads and the bidirected edges from two-vertex heads.
The criterion compares observational m-separations.
[UAI 2020, §3.3 and Algorithm 2](https://proceedings.mlr.press/v124/hu20a/hu20a.pdf#page=8)

## Figure 2(i)

[AncestralProjection.lean](../../OpenCausalScience/Papers/HuEvans2020/AncestralProjection.lean)
computes the singleton tails and two-vertex heads using ancestral sets and
districts. On Figure 2(i), `projected_edges` checks that the projection
adds the bidirected edge between vertices 1 and 2 and preserves all input
edges. `same_separation` compares the input with the expected output
for every distinct singleton endpoint pair and disjoint conditioning set.
[Figure 2(i)](https://proceedings.mlr.press/v124/hu20a/hu20a.pdf#page=7)

## General preservation of ancestors

[ProjectionAncestry.lean](../../OpenCausalScience/Papers/HuEvans2020/ProjectionAncestry.lean)
proves that Algorithm 2 preserves every directed arrow and adds
directed arrows only between existing ancestors and descendants.
`ancestors_preserved` gives equality of directed ancestor sets for
every target set. `bidirected_joins_incomparable` proves that a projected
bidirected edge joins vertices incomparable in the retained ancestor
relation. Equality of augmented ancestral graphs, and thus maximality
and full m-separation preservation, remain open.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | UAI 2020, PMLR 124 | Source comparison of Algorithm 2 and Figure 2(i) | `gpt-6.3-astra` | `persistent` | Singleton heads provide the directed part and two-vertex heads the bidirected part. Ancestor preservation alone does not give the full equivalence result. |
