# Wang, Du and Zhou (2025), MAG listing

<!-- topic: Graph equivalence -->

Tian-Zuo Wang, Wen-Bo Du and Zhi-Hua Zhou, *Polynomial-Delay MAG Listing with Novel Locally Complete Orientation Rules*, PMLR 267, pp. 62804–62824. Algorithm 1 branches on the circles at a selected vertex and propagates singleton background knowledge using orientation rules. Theorem 1 gives local completeness for states compatible with local transformation. Theorem 2 and Appendix D.3 use this to list the full MAG class. [Proceedings](https://proceedings.mlr.press/v267/wang25y.html)

## Branching correctness

`matches_assign_iff` proves that orienting a circle selects exactly the completions with the chosen tail or arrowhead. `ValidTree.mem_leaves_iff` proves that a finite tree of such splits with sound mark-retaining updates and admissible fully marked leaves lists exactly the compatible completions of its root. `ValidTree.nodup_leaves` proves the two branches of a split are disjoint. These are reference theorems for the enumeration step. The graph-level proofs that the rule implementation gives such refinements and that the emitted leaf states are all admissible remain separate, including the local-transformation invariants in Appendix D.3. [Lean branching](../../OpenCausalScience/Papers/WangDuZhou2025/Branching.lean) · [Orientation refinement](../../OpenCausalScience/Discovery/OrientationClosure.lean)

## CGA implementation and Figure 1

Python's `list_mag_equivalence_class` requires a `ClosedPAG`. It branches on its remaining circle marks, applies listing rules, validates the leaves, and returns the complete tuple when it fits the supplied limit. If another member would exceed `max_members`, it raises without returning a partial class. A full native class-LEG stream has a narrower output domain. [CGA Python source](https://github.com/snu-causality-lab/cga/blob/61cc073a94cba296da1a539e0325eec16d5e355c/python/src/causal_graph_algorithms/mag_listing.py) · [Class LEGs](zhang-spirtes-2005-legitimate-mark-changes.md#class-legs-and-reverse-search)

The Figure 1 fixture compares the Python API with an independent fixed-skeleton search of 1,024 candidate endpoint assignments. The oracle finds 30 equivalent MAGs, with ten satisfying the singleton background knowledge in Figure 1(d). All ten have the stated orientation `B → C`. The four-vertex census separately compares each closed PAG and complete listing against all 3,045 MAGs in 251 m-separation classes. The counts come from the finite comparisons. Theorem 3's delay bound concerns the published algorithm. CGA's unbridged-path predicate uses an exact search without that delay bound. [CGA fixture](https://github.com/snu-causality-lab/cga/blob/61cc073a94cba296da1a539e0325eec16d5e355c/tests/fixtures/papers/wang_du_zhou_2025_figure1.json) · [CGA Python differential](https://github.com/snu-causality-lab/cga/blob/61cc073a94cba296da1a539e0325eec16d5e355c/tests/python/test_mag_listing_contract.py)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | ICML 2025, PMLR 267, retained and current copies | Source comparison of Algorithm 1, Theorems 1–2 and Appendix D.3 | `gpt-6.3-astra` | `persistent` | The local completeness statement assumes compatibility with local transformation. The branch specification concerns the two possible marks on a circle. The two PDFs differ in bytes and have identical extracted text. |
