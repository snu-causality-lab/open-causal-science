# Guo and Perković (2021), IDGraphs

<!-- topic: Identification -->

Algorithm 1 splits on the first undirected edge of a shortest proper
possibly causal path obstructing identification. Each branch imposes
one direction and closes Meek rules. Theorem 3(iii) concerns the
partition of the represented DAGs. Parts (i) and (ii) concern
identification within a leaf and distinguishability between leaves.
[AISTATS 2021, Algorithm 1 and Theorem 3](https://proceedings.mlr.press/v130/guo21c.html)

## DAG class partition

[IDGraphsPartition.lean](../../OpenCausalScience/Papers/GuoPerkovic2021/IDGraphsPartition.lean)
models the finite tree of splits. `extension_after_split_iff` shows
that a child of an unresolved edge is precisely the subclass agreeing
with the new direction, using the existing Meek extension-preservation
theorem. `SplitTree.membership_count` proves that a DAG in the initial
class belongs to exactly one leaf occurrence. A DAG outside the class
belongs to none. This proves coverage and disjointness for the
completed tree without requiring a particular order of unresolved edges.

The leaf formula uses [Perković's partial causal ordering](perkovic-2020-partial-causal-order.md)
for bucket ordering. Further OCS obligations include the refinement from
the executable shortest offending path search to the split tree, nonempty
identifying leaves, and the pairwise functional distinction and minimal
enumeration in Theorem 3(i)–(ii). Budgets bound operations in the Python
planner. [CGA implementation and tests at `61cc073`](https://github.com/snu-causality-lab/cga/blob/61cc073a94cba296da1a539e0325eec16d5e355c/tests/python/test_mpdag_identification.py)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | AISTATS 2021, PMLR 130 | Source comparison of IDGraphs Algorithm 1 and Theorem 3 | `gpt-6.3-astra` | `persistent` | The split uses the first undirected edge on a shortest obstructing path. The class partition and effect comparison are separate claims. |
