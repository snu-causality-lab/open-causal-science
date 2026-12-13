# Liu et al. (2026), local discovery from multiple hard interventions

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)

The checks use arXiv:2612.10686v1, *Local Causal Discovery from
Multiple Interventional Datasets with Latent Variables*. The source
archive contains `Arxiv.tex` and has SHA-256
`830a9d8a4c666f037e562d6873d681e68f1e3dc9930da3184ea69787bca3d600`.
The paper assumes common observed variables, hard intervention targets
among them, latent variables, no selection bias, and the oracle CI
setting with Markovness and faithfulness. Assumption 1 requires each
variable to be untreated in some regime for a nonempty regime list.
[arXiv v1](https://arxiv.org/abs/2612.10686v1) ·
[TeX source](https://arxiv.org/src/2612.10686v1) ·
[Problem setup](https://arxiv.org/pdf/2612.10686v1#page=5)

## Projected edges and cross-regime removal

[InterventionProjection.lean](../../OpenCausalScience/Papers/LiuEtAl2026MILCS/InterventionProjection.lean)
checks that cutting incoming arrows into observed targets before latent
projection has the same effect on the projected edges as cutting
arrowheads at those targets after projection. An original projected
arrow survives exactly when its head survives. An original projected
bidirected edge survives exactly when both heads survive. The proof
reuses the directed latent path and common latent ancestor
characterizations of [Evans's projection](evans-2016-margins-of-bayesian-networks.md).

`projected_arrow_survives` isolates the step behind Theorem 1's
parent-and-child coverage. The source connects this edge to a
post-intervention MAG adjacency and then to the corresponding
population blanket. `conservative_regimes_can_erase_bidirected_edge`
checks the separate bidirected case. With a latent parent of two
observed variables and a singleton intervention on each in turn, the
regime list is conservative and the original bidirected edge disappears
in both regimes. [Theorem 1 and Appendix E.1](https://arxiv.org/pdf/2612.10686v1#page=6)

`untreated_of_incident_head` and
`nonadjacent_of_regime_separation` give the ADMG steps of Appendix E.4.
Two incident arrowheads in the same cut ADMG force their endpoints to
be untreated. A separating set for these endpoints in that regime
then excludes an original edge, since it would have survived the cut
and provided a one-edge active walk. Applying this result to Algorithm
1 uses the paper's premises connecting the locally learned marks and
CI tests to the regime graph. [Lemma 1](https://arxiv.org/pdf/2612.10686v1#page=8) ·
[Appendix E.4](https://arxiv.org/pdf/2612.10686v1#page=30)

## Finding a separator in the target blanket

[BlanketSeparator.lean](../../OpenCausalScience/Papers/LiuEtAl2026MILCS/BlanketSeparator.lean)
proves `exists_blanket_separator_iff`. For any distinct pair, a
separator exists exactly when one exists inside the first vertex's
collider blanket. A witness is the set of its neighbors in the
collider augmentation of the endpoints' anterior set, with the
other endpoint excluded. The proof uses the
[augmentation equivalence](richardson-spirtes-2002-ancestral-graphs.md).
For the population application in Theorem 2, the source identifies
the graphical blanket with the population blanket under faithfulness
and uses maximality to translate separator existence into an
adjacency decision. [Theorem 2](https://arxiv.org/pdf/2612.10686v1#page=7) ·
[Appendix E.2](https://arxiv.org/pdf/2612.10686v1#page=28)

The remaining steps are the local v-structures in Theorem 3, the
simultaneous endpoint marks on an inducing-path witness in Theorem 4,
and the orientation and recursion obligations in Theorem 5.

From the repository root, build the two modules.

```sh
lake build +OpenCausalScience.Papers.LiuEtAl2026MILCS.InterventionProjection +OpenCausalScience.Papers.LiuEtAl2026MILCS.BlanketSeparator
```
