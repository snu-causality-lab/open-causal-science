# Liu et al. (2026), local discovery from multiple hard interventions

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)

> **Verified counterexample** · [Appendix G, Proposition 1](#cross-regime-orientation-in-algorithm-3) · OrientG can add a tail with no matching edge or inducing path in the original ADMG.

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


`all_others_separation_iff_not_in_blanket` checks Algorithm 2's
graphical CI test. Conditioning on all vertices other than the two
endpoints reduces the query to testing their adjacency in the full
collider augmentation. This is membership in the graphical blanket.
[Algorithm 2](https://arxiv.org/pdf/2612.10686v1#page=11)

## Unshielded colliders in Theorem 3

[LocalColliders.lean](../../OpenCausalScience/Papers/LiuEtAl2026MILCS/LocalColliders.lean)
checks the centered V1 implication and both directions of V2 at the
level of exact separator search and R0. In V1, the two target
adjacencies transfer to the full MAG. The separator of the outside pair
omits the middle, so both edges have arrowheads there. In V2, the forward
direction uses full-MAG nonancestry for the two heads at the off-center
middle. If the off-center pair were nonadjacent, its anterior-augmented
neighbor separator would lie inside the target blanket. The reverse
direction uses Theorem 2 for the outside pair, and a separating set
must omit the middle of a length-two collider. The full-MAG
interpretation of the locally learned heads is a premise of the
forward theorem. [Theorem 3](https://arxiv.org/pdf/2612.10686v1#page=7) ·
[Appendix E.3](https://arxiv.org/pdf/2612.10686v1#page=28)

## Witnesses for retained edges in Theorem 4

[InducingWitnesses.lean](../../OpenCausalScience/Papers/LiuEtAl2026MILCS/InducingWitnesses.lean)
proves that an inducing path with its raw endpoint marks survives
restoring the edges cut by an intervention. A head supported by regime
nonancestry lifts both to an inducing path and, when the original pair
has a direct adjacency, to a direct edge.
`retained_marks_jointly_realized` combines separately supported
endpoints into one witness of the required kind. Two opposite tails
would require opposing directed ancestries.

[IntegratedR1.lean](../../OpenCausalScience/Papers/LiuEtAl2026MILCS/IntegratedR1.lean)
also gives the Phase I tail step for R1. Both adjacencies have
inducing witnesses in the separating regime. If both enter the
middle, they concatenate in the collider augmentation of the
query's anterior graph, contradicting the separation. Where the
original pair has a direct edge, the proof shows that the edge
oriented by R1 must be present in the original ADMG. The formal
integration results take the regime MAG-to-ADMG inducing witnesses
and the sound local marks as premises.
[Appendix E.5](https://arxiv.org/pdf/2612.10686v1#page=31) ·
[Appendix F](https://arxiv.org/pdf/2612.10686v1#page=33)

## Cross-regime orientation in Algorithm 3

[OrientGExample.lean](../../OpenCausalScience/Papers/LiuEtAl2026MILCS/OrientGExample.lean)
checks a nine-observed-vertex counterexample to Proposition 1.
Take focal vertex $B$, directed chains
$B\to M\to G$, $B\to N\to G$, $K\to H\to G$, and $L\to H$,
and bidirected chain
$U\leftrightarrow A\leftrightarrow B\leftrightarrow K\leftrightarrow L\leftrightarrow G$.
Each bidirected edge can be realized by its own latent parent. The two
hard intervention targets $\{H\}$ and $\{A\}$ meet Assumption 1.

For a population realization, use a linear Gaussian model on this DAG
with independently randomized hard interventions as in Eq. (1).
The nonfaithful parameters in each post-intervention DAG have measure
zero. Each regime takes a coordinate projection of the shared edge
coefficients and noise variances, including the separate randomized
target variances. The union of the two excluded sets still has measure
zero, so one model can give both faithful CI oracles.
[Eq. (1)](https://arxiv.org/pdf/2612.10686v1#page=5) ·
[Gaussian faithfulness](https://doi.org/10.1214/12-AOS1080)

| Regime | Information in the first round at $B$ |
| --- | --- |
| $do(H)$ | $A$ and $G$ are dependent marginally and have the unique singleton separator $\{B\}$. The unshielded collider $A$–$B$–$K$ supplies a head at $B$ on $A$–$B$. The $B$–$G$ edge is absent from the regime skeleton. |
| $do(A)$ | $A$ is isolated. The inducing path $B\leftrightarrow K\leftrightarrow L\leftrightarrow G$ gives a $B$–$G$ adjacency. The unshielded collider $B$–$G$–$H$ supplies a head at $G$. |

Neither regime supplies an $A$–$G$ edge, so the triple in the
merged graph is unshielded. In $do(H)$ the only candidates for a middle
vertex on $B$–$V$–$G$ are $M$ and $N$. Both are noncolliders, so the
$B$-focused extraction has no edge incident to $G$. Definition 1
requires an incident head at $G$ to use a $B$–$G$ separation from
that regime to remove the merged edge. The procedure stores separators
before focal extraction, so it still records $\operatorname{Sep}_{do(H)}(A,G)=\{B\}$.

In $do(A)$ every other neighbor of $B$ is adjacent to $G$, so Phase I
R1 supplies no tail at $B$ on $B$–$G$. Since $B$ is an ancestor of $G$
in this regime, the sound local rules also cannot put a head at $B$
on that edge. The merged graph therefore contains the unshielded triple
$A *\!\to B \circ\!\to G$. Algorithm 3 uses the stored $A$–$G$ separator
and the head at $B$ on $A$–$B$, both from $do(H)$, to set $B\to G$.

The original ADMG has no direct $B$–$G$ edge. A walk leaving $B$
with a tail starts through $M$ or $N$, and it cannot continue to
$G$ using only collider turns. Thus even though $B$ is an ancestor of
$G$, its inducing witness begins with a head at $B$. The Lean
check uses the actual transitions of a collider walk and verifies the
bidirected inducing witness separately.
[Definition 1](https://arxiv.org/pdf/2612.10686v1#page=9) ·
[Algorithm 3 and Proposition 1](https://arxiv.org/pdf/2612.10686v1#page=35)

The verified restriction in `same_regime_r1_sound` also requires a
witness for $B$–$G$ in the regime furnishing the separator and the
head on $A$–$B$. This excludes the example and establishes a single
inducing witness with the two proposed marks. If the original pair
has a direct edge, `same_regime_r1_direct` also establishes the
corresponding direct mark. The printed rule's first-round failure
breaks the invariant used in Appendix E.6 to prove Theorem 5.
The printed stopping condition leaves “determined” unspecified.
In the first regime, R0 on $U$–$A$–$B$, $A$–$B$–$K$, and
$B$–$K$–$L$ gives $A\leftrightarrow B\leftrightarrow K$.
R1 orients $B\to M$ and $B\to N$ using the head on $A$–$B$.
These definite marks survive the merge. With the new $B\to G$,
all marks on edges incident to $B$ are then definite. Stopping at
that point returns the erroneous edge. Proposition 1 already fails
at the first application, regardless of the stopping choice.
[Theorem 5](https://arxiv.org/pdf/2612.10686v1#page=11) ·
[Appendix E.6](https://arxiv.org/pdf/2612.10686v1#page=32)

The finite Lean check covers conservativity, the two blanket regions
and exact oracle skeletons around $B$, the unique singleton separator
for $A,G$ in $do(H)$, the induced adjacency in $do(A)$, and the failed
original endpoint witness. The first-round deduction above applies
the source's local orientation, extraction and merging steps to those
facts. Population faithfulness, the general marginal MAG/PAG bridge,
and an implementation of the full MILCS loop remain outside this
formalization.

From the repository root:

```sh
lake build
lake env lean OpenCausalScience/Axioms.lean
```

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | arXiv 2612.10686v1, PDF and source archive | Source comparison of Appendix G, Proposition 1 | `gpt-6.3-astra` | `persistent` | The archived Arxiv.tex states soundness of every OrientG orientation under oracle tests. The objection concerns a single tail. |
