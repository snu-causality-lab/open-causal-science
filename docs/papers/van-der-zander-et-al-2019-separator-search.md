# Van der Zander, Liśkiewicz and Textor (2019), separator enumeration and minimum cost

<!-- topic: Graph separation -->

[Paper index](../paper-checks.md)

The reference routines take disjoint endpoint sets `X` and `Y` and constraints `I ⊆ R` excluding both endpoints. The goal is to list or optimize over m-separators `Z` with `I ⊆ Z ⊆ R`. The source is *Separators and Adjustment Sets in Causal Graphs*, Artificial Intelligence 270, pp. 1–40. [Published article](https://doi.org/10.1016/j.artint.2018.12.006) · [Author copy, v3](https://arxiv.org/abs/1803.00116v3)

## Feasibility-pruned enumeration

[MixedSeparatorEnumeration.lean](../../OpenCausalScience/Graph/MixedSeparatorEnumeration.lean) proves `MixedGraph.SeparatorEnumeration.list_m_separators_correct` for the finite Lean procedure. Its include branch requires the selected optional vertex and its exclude branch forbids it. The two intervals partition the parent interval without overlap. The executable feasibility test rules out exactly the intervals containing no separator. At a leaf the required and allowed sets coincide. Every output is in the initial interval, every separator in that interval occurs, and the list has no duplicates. With the minimal flag, the same search filters on inclusion minimality relative to the **original** required set. [Author copy, ListSep and Proposition 9](https://arxiv.org/pdf/1803.00116v3#page=18)

## Minimum cost through a node-split cut

[MinimumCostSeparator.lean](../../OpenCausalScience/Graph/MinimumCostSeparator.lean) proves two correspondences. `SeparatorBoundary.MinimumCost.feasible_cut_cost_iff` equates costs of feasible vertex separators in the auxiliary graph with capacities of directed cuts below finite infinity. An eligible vertex costs its weight on the in-to-out arc. Adjacency arcs, terminal links, and in-to-out arcs of uncuttable vertices have capacity greater than the total removable cost. A cut below that threshold decodes exactly its crossing split arcs. The converse constructs a cut encoding any eligible vertex separator.

`MixedGraph.MinimumCost.m_separator_cost_at_most_iff_split_cut` proves the reduction from the original constrained problem for every natural cost bound. It uses the fixed anterior augmentation, removes the required vertices from the auxiliary network, and adds their weight as a fixed offset. Intersecting a permitted separator with that anterior set preserves separation and cannot increase its cost. Giving nonallowed and auxiliary vertices zero weight in the total makes the finite infinity equal to one plus the sum of the allowed costs. Scaling a finite list of positive rational weights by a common denominator preserves the minimizing sets; the Lean bound is stated for natural weights. The [latent-root expansion](van-der-zander-liskiewicz-2020-minimal-separators.md#mixed-graph-minimal-separators) supplies separation preservation for the ADMG route, keeping added roots uncuttable. [Author copy, FindMinCostSep and Proposition 5](https://arxiv.org/pdf/1803.00116v3#page=14)

## CGA replay and remaining obligations

CGA `61cc073` uses a lazy stack traversal for `iter_m_separators`, with the same interval branching and a leaf filter when `minimal=True`. Its `find_minimum_cost_m_separator` uses exact rational capacities and an augmenting-path solver. [CGA source](https://github.com/snu-causality-lab/cga/blob/61cc073a94cba296da1a539e0325eec16d5e355c/python/src/causal_graph_algorithms/separator_search.py)

The [original 3,652-query replay](../cga.md#compare-constrained-minimal-m-separators) compares the existing Lean and CGA constrained-minimality implementations to a simple-path subset oracle. Adding `--check-search` to its Python command compares CGA's all/minimal output sets and absence results to the full feasible subset universe and checks exact rational minimum costs. The Lean enumeration and cut reduction are reference theorems. The replay exercises the Python implementation on the finite universe.

At OCS `42edd38` and CGA `61cc073`, both comparisons agreed for all
3,652 queries on 138 mixed graphs.

The Python stack and residual solver have separate refinement obligations. The resource limit counts visited search states or residual BFS expansions and may interrupt a partially consumed stream. An interrupted stream gives no completeness conclusion. The proofs give neither a delay bound for the leaf-filtered minimal iterator nor a runtime or budget bound for the Python solver. Proposition 10's polynomial-delay minimal enumeration uses a different procedure. [Author copy, ListMinSep and Proposition 10](https://arxiv.org/pdf/1803.00116v3#page=18)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | Artificial Intelligence 270 (2019), arXiv 1803.00116v3 | Source comparison of ListSep, FindMinCostSep and Propositions 5 and 9 | `gpt-6.3-astra` | `persistent` | **Corrected.** The routines and propositions are on PDF pp. 18 and 14, respectively. The constraints distinguish required and allowed vertices. Minimality in the enumeration is relative to the original required set. |
