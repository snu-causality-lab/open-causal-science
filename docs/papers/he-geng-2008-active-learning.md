# He and Geng (2008), active learning with intervention experiments

<!-- topic: Experimental design -->

[Paper index](../paper-checks.md)

> **Verified discrepancy** · [Table 5](#figure-3-and-tables-36) · The listed sizes give natural-log entropy about 1.3580 for targeting vertex 4, compared with the printed 1.3480.
> **Verified discrepancy** · [Table 7](#the-tree-component-and-table-7) · The tree formula preceding the table omits the outcome in which the target itself is the root.

Section 4.3 chooses a singleton target by minimizing the largest remaining
subclass or maximizing the entropy of the subclass sizes. For a uniform
prior on the current DAGs, a block of size $l_i$ has mass $l_i/L$.
With perfect intervention and a fixed observational skeleton, the cut
skeleton records the orientations incident to the target. Equality of
cut skeletons is therefore equivalent to equality of the target's
parent sets. The existing general Lean theorem
`cut_skeleton_iff_crossing_directions` proves the crossing-edge
characterization. [JMLR article](https://www.jmlr.org/papers/v9/he08a.html) ·
[Section 4.3, pp. 2534–2537](https://www.jmlr.org/papers/volume9/he08a/he08a.pdf#page=12) ·
[Interventional equivalence](hauser-buhlmann-2012-interventional-equivalence.md#the-graphical-criteria-in-theorem-10)

## Figure 3 and Tables 3–6

[SingletonPartitions.lean](../../OpenCausalScience/Papers/HeGeng2008/SingletonPartitions.lean)
enumerates the orientations of the skeleton
$12,13,23,24,34,45$, then tests acyclicity by deleting sources and
discards unshielded colliders. `figure4_is_exact_enumeration` matches the
12 labeled DAGs in Figure 4. `figure3_keys_match_cut_skeletons` checks
that grouping by the parent set agrees with grouping by the actual cut
skeleton for each target. `figure3_outcomes` gives every block in
Tables 3–6 and the symmetric case of $V_3$.

| Target | Block sizes in lexicographic parent-set order | Largest block |
| --- | --- | --- |
| $V_1$ | 2, 1, 8, 1 | 8 |
| $V_2$ | 3, 1, 2, 1, 3, 2 | 3 |
| $V_3$ | 3, 1, 2, 1, 3, 2 | 3 |
| $V_4$ | 2, 1, 6, 1, 2 | 6 |
| $V_5$ | 2, 10 | 10 |

`figure3_objectives` verifies the maximum sizes, the common denominator
$L=12$, and the integers $\prod_i l_i^{l_i}$. Since
$H=\log L-(1/L)\log(\prod_i l_i^{l_i})$, minimizing that integer gives
the entropy ranking for a fixed $L$. Both objectives select $V_2$ or
$V_3$. Substituting the exact masses for $V_4$ into the paper's entropy
formula gives approximately $1.357977855$. The printed $1.3480$ in
Table 5 and the preceding paragraph leaves the target ranking unchanged.
The Lean checks use exact masses and integers. The logarithm evaluation
is a separate numerical check. [Figure 3](https://www.jmlr.org/papers/volume9/he08a/he08a.pdf#page=7) · [Figure 4](https://www.jmlr.org/papers/volume9/he08a/he08a.pdf#page=8) ·
[Tables 3–6](https://www.jmlr.org/papers/volume9/he08a/he08a.pdf#page=14)

## The tree component and Table 7

In Figure 1 the tree component is $V_3-V_1-V_2-V_4$.
The fixed arrows $V_2\to V_5$ and $V_3\to V_5$ stay in each cut graph.
Figure 2 labels the four roots $V_1,V_2,V_4,V_3$ as
$G,G_1,G_2,G_3$, respectively. For target $V$, the empty-parent outcome
contains exactly the DAG rooted at $V$. Each nonempty-parent outcome
corresponds to roots in the branch entered from that parent.
The table includes the root singleton in every denominator of four.
The preceding formula sums only over branches, so its list of masses
needs this additional term to match the table.
[Tree entropy formula, p. 2536](https://www.jmlr.org/papers/volume9/he08a/he08a.pdf#page=14)

`figure2_tree_is_exact_enumeration`, `tree_keys_match_cut_skeletons`,
`table7_outcomes`, and `table7_target_root_singletons` check the
enumeration, parent-key correspondence, rows and root singletons on
this fixture. `table7_objectives` gives maximum block sizes
$(2,2,3,3)$ and entropy products $(4,4,27,27)$ in target order.
[Figure 1](https://www.jmlr.org/papers/volume9/he08a/he08a.pdf#page=3) · [Figure 2](https://www.jmlr.org/papers/volume9/he08a/he08a.pdf#page=4) ·
[Table 7](https://www.jmlr.org/papers/volume9/he08a/he08a.pdf#page=15)

## Replay

The [Lean replay](../../replay/HeGengSingleton.lean) exports both cases
as [JSON](../../replay/fixtures/he-geng-singleton.json). A set bit in a
DAG mask directs the corresponding undirected edge from its first
endpoint to its second, using the listed edge order. For Figure 4
the IDs are the printed numbers 1–12. For Figure 2 the IDs 0–3
represent $G,G_1,G_2,G_3$. Outcome masses use the listed numerator and
common denominator of each target.

```sh
lake build OpenCausalScience.Papers.HeGeng2008.SingletonPartitions
lake env lean -DwarningAsError=true replay/HeGengSingleton.lean
```

The new Lean results are finite computations. The general analysis of
sequential designs, statistical orientation tests and sampling
approximation in the paper remains outside these checks.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | JMLR 9 (2008) | Source comparison of §4.3, Tables 5 and 7 | `gpt-6.3-astra` | `persistent` | The sizes 6, 1, 1, 2, 2 give 1.357978 nats. Table 5 prints 1.3480. The tree formula separately omits the target-root case. |
