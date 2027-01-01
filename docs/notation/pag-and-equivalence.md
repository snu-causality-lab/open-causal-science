# PAGs, MAGs, and equivalence classes

[Notation index](README.md) · [Graph operations](README.md#graph-operations) · [Fixed-graph identification](identification.md)

## Graph views

A maximal ancestral graph (MAG) has tail and arrowhead marks. A complete partial ancestral graph (PAG) records the adjacencies and invariant marks of its represented MAG class. A circle indicates a mark that varies in that class. [Zhang (2008), JMLR, Definitions 1 and 3](https://www.jmlr.org/papers/v9/zhang08a.html)

| CGA object | Scope |
| --- | --- |
| `ClosedPAG.from_mag` | Invariant marks over the full MAG equivalence class. |
| `CausalPAG.from_mag` | The no-selection graph view. The source MAG has no undirected edges. |
| `orient_fci_skeleton` | Raw endpoint topology computed from a supplied skeleton and separating sets. |

The OCS FCI companion checks individual R0–R10 soundness and saturation given a covering list of sound actions. CGA scanner correspondence and completeness of invariant marks are separate proof obligations. Ali–Richardson–Spirtes' MAG equivalence companion checks adjacency and unshielded collider invariance and gives examples that distinguish this scope from the full collider-with-order criterion. [CGA graph views](https://github.com/snu-causality-lab/cga/blob/a1c0ddb/docs/reference/MAG_ENUMERATION.md) · [OCS FCI](../papers/zhang-2008-fci-orientation-rules.md#iterating-orientation-rules-on-a-fixed-skeleton) · [OCS MAG equivalence](../papers/ali-richardson-spirtes-2009-mag-equivalence.md)

## Ancestry and separation

R-86's `PossAn` and `PossDe` closures include their seeds. A possibly directed path has no arrowhead at the earlier endpoint of any consecutive edge. A directed path requires a directed edge at every step. The LaPlante–Perković conditional-adjustment predicate and CGA's MPDAG identification also inspect backward chords. On `A — B — C` with `C → A`, edgewise traversal from `A` reaches `C` through `B`, while the chord-aware criterion excludes `C`. [R-86, §2](https://causalai.net/r86.pdf#page=3) · [LaPlante–Perković, §2](https://proceedings.mlr.press/v238/laplante24a/laplante24a.pdf#page=3) · [CGA path search](https://github.com/snu-causality-lab/cga/blob/a1c0ddb/python/src/causal_graph_algorithms/_published_paths.py)

Zhang's *definitely m-separated* and R-86's *m̂-separated* both exclude possibly m-connecting paths. R-86's *m-separated* test excludes definite m-connecting paths. Use the separation condition and manipulated graph specified by each calculus rule. Zhang's causal-reasoning paper in JMLR gives the calculus, and his *Artificial Intelligence* paper gives the FCI rules. [Zhang, JMLR, §4.3](https://www.jmlr.org/papers/v9/zhang08a.html) · [R-86, Definition 2](https://causalai.net/r86.pdf#page=4) · [Definition 3](https://causalai.net/r86.pdf#page=5) · [Zhang, FCI](https://doi.org/10.1016/j.artint.2008.08.001)

## Districts and buckets

A district or c-component is a maximal bidirected-connected set in the specified fixed diagram or retained subgraph. In a PAG a pc-relation is witnessed by a collider path with invisible edges. In `A ◦−◦ B ◦−◦ C`, the adjacent pairs are pc-related, while `A` and `C` are outside that relation. All three vertices form one PAG circle bucket. An MPDAG bucket uses undirected edges. The 2019 paper's DC-forests use dc-components in a MAG or PAG. R-86 Appendix Definition 7's C-forest is an object in a causal diagram. [ICML 2019, Definitions 2 and 4–8](https://proceedings.mlr.press/v97/jaber19a.html) · [R-86, Appendix Definitions 7–11](https://causalai.net/r86.pdf#page=13) · [OCS representative example and region quotient](../papers/jaber-zhang-bareinboim-2019-idp.md)

CGA's marginal IDP carries visibility labels from its input `CausalPAG` and computes circle buckets on the current vertex set. State the ambient graph for any visibility label. OCS's visibility result excludes an inducing walk into the source under the companion's no-selection projection interface. [CGA marginal IDP source](https://github.com/snu-causality-lab/cga/blob/a1c0ddb/python/src/causal_graph_algorithms/pag_identification.py) · [OCS visibility](../papers/zhang-2008-causal-reasoning.md)

## Marginal IDP and CIDP

`identify_pag_causal_effect` uses the possible-descendant bucket test of marginal IDP, Algorithm 1 of the full May 2022 report R-86. Its target is a common functional of the observed joint across represented diagrams. `NonIdentifiedPAGEffect` gives a nonidentification outcome for that class and records the terminal target and kernel vertex sets as diagnostics. OCS checks Example 3's graph steps and Proposition 2's bucket quotient under explicit mechanism, factorization, and support premises. [R-86, §4.1](https://causalai.net/r86.pdf#page=6) · [OCS R-86 companion](../papers/jaber-et-al-2022-marginal-idp.md) · [CGA API scope](https://github.com/snu-causality-lab/cga/blob/a1c0ddb/docs/reference/PUBLISHED_IDENTIFICATION.md#equivalence-classes)

`identify_pag_conditional_effect` implements Algorithm 2 (CIDP) for a no-selection `CausalPAG`. It uses Rule 2 in both directions, calls marginal IDP on the reduced joint, and normalizes on positive evidence cells. `UnresolvedConditionalPAGEffect` reports where the procedure stopped, with the first blocked action exchange and its path or the terminal marginal IDP frame. [CGA CIDP API](https://github.com/snu-causality-lab/cga/blob/a55e6643a0b0ff882cd49c9649d0bb91c4e316d0/docs/reference/PUBLISHED_IDENTIFICATION.md#conditional-effects-in-a-pag)

OCS checks the single-vertex exchanges under the corresponding independence premises and traces Figure 5, with the simplified IDP output supplied as a premise. In Figure 4(c), the forests on $\{X,Z\}$ and $\{Z\}$ give an exact reduced-joint hedge. Two Lean models using a subset of the pictured inputs agree on the positive observed law and disagree on the original conditional effect. [OCS's CIDP checks](../papers/jaber-et-al-2022-marginal-idp.md#rule-2-exchanges-and-normalization-in-cidp) · [Figure 4 witness](../papers/jaber-et-al-2022-marginal-idp.md#figure-4bc-and-the-exact-reduced-joint)

The Appendix E review records when the constructed forest is a hedge for the full reduced joint and where survival after the fixed-graph Rule 2 exchanges still needs a proof. [OCS Appendix E review](../papers/jaber-et-al-2022-marginal-idp.md#appendix-e-and-exact-reduced-joints) · [Exact-query hedge correction](../papers/shpitser-2023-id-failure.md)
