# Ali, Richardson and Spirtes (2009), MAG equivalence

<!-- topic: Graph equivalence -->
<!-- index-anchor: ali-richardson-and-spirtes-2009-mag-equivalence -->

[Paper index](../paper-checks.md)

[Proposition 3.6 and Figures 4 and 6](https://doi.org/10.1214/08-AOS626) separate adjacency and unshielded-collider agreement from the additional constraints in Theorem 3.7. Lean proves Proposition 3.6 when each nonadjacent pair has a separating set. In Figure 4, the first two graphs have identical separation signatures. The first and third share adjacencies and unshielded colliders, while their answers differ for one conditioning query. Both panels in Figure 6 verify equivalence by inspecting all legal singleton queries, and the displayed vertex sequence has different discriminating-path status between members. The general colliders-with-order algorithm remains a separate proof obligation. [Necessary conditions](../../OpenCausalScience/Papers/AliRichardsonSpirtes2009/EquivalenceNecessary.lean) · [Figures 4 and 6](../../OpenCausalScience/Papers/AliRichardsonSpirtes2009/Figures4And6.lean)

## Triples with order

`OrderAtMost` encodes Definition 3.11 using cumulative bounds. Its base requires an unshielded triple. Each next bound retains prior triples and adds those with a simple discriminating path whose preceding colliders have prior order. A triple's order is its least bound. `OrderedPrefix.transfer` proves the transfer step from Lemma 3.10 using a common separating set of the path's endpoints, and `same_order_and_collider` proves Proposition 3.12. Given finite ancestral marked graphs with a separating set for each nonadjacent pair and the same separations, every ordered triple has the same order and collider status in both graphs. Undirected edges are allowed. [Ordered triples](../../OpenCausalScience/Papers/AliRichardsonSpirtes2009/OrderedTriples.lean) · [Common separator test](../../OpenCausalScience/Papers/Zhang2008OrientationRules/DiscriminatingPaths.lean)

`same_order_and_collider_of_containment` proves Lemma 3.13. Given the same adjacencies and mutual containment of each graph's ordered colliders in the other graph's full collider set, orders and collider status agree. This supplies the transfer of ordered noncolliders as well. The proof derives the truncated noncollider marks from the containment premise, so this implication needs no m-separation equivalence assumption. [Lemma 3.13](https://arxiv.org/abs/0908.3605) · [Lean proof](../../OpenCausalScience/Papers/AliRichardsonSpirtes2009/OrderedTriples.lean)

## Appendix decision procedure

The output `T` of Table A.2 lies between the colliders with order and the invariant colliders. Table A.3 compares adjacencies and tests each graph's `T` against the other graph's collider set. Proposition 3.12 supplies the order-invariance direction of Theorem 3.7. The converse through minimal m-connecting paths, the pair-graph reachability argument for Table A.2's two inclusions, and the implementation refinement remain open here. [Source, Definition 3.11 and Appendix](https://arxiv.org/abs/0908.3605)

CGA's Python `mag_markov_equivalent` implements Tables A.1–A.3 for validated MAG views with the same labels. It and the native equivalence test have finite comparisons with all-conditioning-set m-separation signatures. The four-vertex CGA census is implementation evidence. The Lean figure replays and the reference lemmas above have their own graph definitions. [CGA Python contract](https://github.com/snu-causality-lab/cga/blob/61cc073a94cba296da1a539e0325eec16d5e355c/tests/python/test_mag_equivalence_contract.py) · [CGA C differential](https://github.com/snu-causality-lab/cga/blob/61cc073a94cba296da1a539e0325eec16d5e355c/tests/differential/check_c_mag_equivalence_dump.py)

The direct C replay at CGA `61cc073` passed all 15,625
four-vertex inputs, covering 3,045 MAGs in 251 equivalence classes.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-19 | [Annals of Statistics 37(5B)](https://doi.org/10.1214/08-AOS626) | Proposition 3.6, Theorem 3.7 and Figures 4 and 6. Compared all singleton separation signatures and checked the Figure 4 order-one collider and Figure 6 discriminating-path distinction. | `gpt-6.2-sol` | `ultra` | [Figures 4 and 6](../../OpenCausalScience/Papers/AliRichardsonSpirtes2009/Figures4And6.lean) |
| 2027-01-01 | Ann. Statist. 37 (2009), author reprint | Source comparison of Proposition 3.6, Theorem 3.7 and Definition 3.11 | `gpt-6.3-astra` | `persistent` | Adjacencies and unshielded colliders are necessary. The equivalence criterion uses colliders with order. |
