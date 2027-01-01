# Nandy, Maathuis and Richardson (2017), joint-IDA

<!-- topic: Graph equivalence -->

[Paper index](../paper-checks.md)

Algorithm 5.1 enumerates jointly valid parent tuples for several interventions from a true CPDAG. Theorem 5.1 compares the semi-local enumeration with the full enumeration. The same distinct tuples occur, and the ratios of their multiplicities agree. [Annals of Statistics, §5](https://doi.org/10.1214/16-AOS1462) · [Author copy, Theorem 5.1](https://arxiv.org/pdf/1407.2451#page=18)

[JointIDA.lean](../../OpenCausalScience/Papers/NandyEtAl2017/JointIDA.lean) proves the support part of Theorem 5.1. `joint_parent_support_iff_componentwise` characterizes the tuples realized by a global representative DAG. Targets in the same chain component must agree with one collider-free orientation of that component. The orientations of distinct components can be assembled independently, with compelled parents preserved. The construction orders all edges crossing components by the [essential-graph component order](andersson-madigan-perlman-1997-essential-graphs.md).

## Relative multiplicities

The assembly theorem and `assembled_restrictions_have_same_edges` identify one choice of component orientations for each full DAG edge set. Conversely, `assembled_edges_eq_iff` proves that different component edge choices give different global edge sets. `assembled_target_parents_eq_iff` shows that two choices yield equal parent tuples exactly when the local incoming edges at every target agree. In particular, adding compelled parents does not identify distinct local tuples.

[RelativeMultiplicities.lean](../../OpenCausalScience/Papers/NandyEtAl2017/RelativeMultiplicities.lean) counts the resulting finite Cartesian product. Each axis lists the distinct edge orientations of a chain component. Its filter specifies the parent tuple on the treatments in that component. `matching_assignments_nodup` excludes repeated assignments when the axes contain distinct elements. `full_multiplicities_share_positive_factor` proves that the full count of each tuple is the semi-local count multiplied by the same positive product of orientation counts for untouched components. `relative_multiplicities_eq` cancels the factor by comparing cross-products. The statements describe the graph decomposition and finite counting separately. The Lean proof leaves the Python orientation search and all estimation routines outside its scope.

## Figure 2 and Example 3

The CPDAG is `1 — 3 — 2`. The candidate DAGs yield the tuples `(∅, {3})`, `({3}, ∅)`, and `({3}, {3})` at treatments `(1, 2)`. Lean checks the four orientations of the path using the [DAG equivalence signature](verma-pearl-1990-dag-equivalence.md). It also proves that each treatment separately can have no parents and that no equivalent DAG realizes both empty sets. Both empty sets would force `1 → 3 ← 2`, introducing an unshielded collider. `Figure2.figure2_counts` checks multiplicity one for each joint tuple and counts 1 and 2 after projection onto vertex `1`. [Author copy, Figure 2 and Example 3](https://arxiv.org/pdf/1407.2451#page=16)

## Independent full-DAG replay

[compare_cga_joint_ida.py](../../replay/compare_cga_joint_ida.py) enumerates all DAGs on up to four labeled vertices by orienting or omitting each possible edge. The oracle filters cycles, groups DAGs by skeleton and unshielded colliders, derives the common arrows from each class and counts its parent tuples directly. It compares the resulting full counts with CGA's semi-local counts times the independently computed untouched factor for every nonempty treatment set. It also checks the Figure 2 counts explicitly. With the [public CGA source at `61cc073`](https://github.com/snu-causality-lab/cga/tree/61cc073a94cba296da1a539e0325eec16d5e355c) on `PYTHONPATH`, run from the OCS root:

```sh
python replay/compare_cga_joint_ida.py
```

The replay at OCS `42edd38` and CGA `61cc073` matched all 2,859
class-and-treatment-set queries. In 205 queries, the untouched
components contributed a factor greater than one. The Figure 2
joint and single-treatment counts also matched.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | Ann. Statist. 45 (2017) and arXiv 1407.2451v3 | Source comparison of Algorithm 5.1, Theorem 5.1 and Example 3 | `gpt-6.3-astra` | `persistent` | Relative multiplicities and the set of valid parent tuples are distinct conclusions. The joint choices must agree inside a component. |
