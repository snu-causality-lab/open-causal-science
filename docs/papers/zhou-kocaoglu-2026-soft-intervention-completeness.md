# Zhou and Kocaoglu (2026), towards completeness under known soft targets

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)

> **Verified discrepancy** · [Appendix C, Algorithm 8](#outer-endpoints-in-the-printed-r0-step) · The printed R0 step fixes outer tails and can exclude a valid I-MAG.

Zhou and Kocaoglu study controlled soft interventions with known targets
and latent confounding. The comparison indicator for a pair of regimes
has outgoing arrows to their target symmetric difference. The paper
gives an exhaustive completion procedure and three faster orientation
rules. This record uses the ICML 2026 proceedings version.
[PMLR](https://proceedings.mlr.press/v306/zhou26s.html) ·
[OpenReview](https://openreview.net/forum?id=dVfJSLGTYm)

## Transit nodes and Figure 1

[TransitNodes.lean](../../OpenCausalScience/Papers/ZhouKocaoglu2026/TransitNodes.lean)
proves the graph implication in Lemma 5.1 from a vertex-simple inducing
path in the augmented ADMG. Its interior vertices are colliders, each
ancestral to at least one endpoint. If the endpoints are an exogenous
indicator and a non-target, the first interior vertex is a target and
an ancestor of the non-target. The remaining path is inducing and starts with a head at
that target. This proves the transit-node step used in Rule 9 when only
one target can supply both the ancestry and the induced adjacency.
[Proceedings PDF, §§4–5](https://raw.githubusercontent.com/mlresearch/v306/main/assets/zhou26s/zhou26s.pdf#page=5)

Figure 1(b) is encoded with both bow pairs retained in the augmented ADMG.
The Lean checks exhibit the inducing path $F\to X\leftrightarrow W$ with
$X\to W$, and verify that $Z$ and $W$ are m-separated by $\{F,X,Y\}$.
For any compatible realization in which $F$ and $W$ are inducing-adjacent
and $Z$ and $W$ are nonadjacent, the only transit candidate for $W$ is
$X$. This yields the directed mark on $X$–$W$ in the I-MAG, as in
Figure 1(e).
[Figure 1](https://raw.githubusercontent.com/mlresearch/v306/main/assets/zhou26s/zhou26s.pdf#page=3)


## Transit rules 10 and 11

[OrientationAudit.lean](../../OpenCausalScience/Papers/ZhouKocaoglu2026/OrientationAudit.lean)
checks two further steps of Theorem 5.9. In Rule 10, a putative
head at $X$ on $Z$–$X$ gives an inducing witness with a head at $X$.
Joining it to the already established transit suffix $X$–$Y$
gives a collider walk in the anterior set of $Z,Y$, since $X$ is
an ancestor of $Y$. This contradicts the nonadjacency of $Z$ and
$Y$. The Lean statement uses the two underlying witnesses and
proves the oracle adjacency.

For Rule 11, follow definite predecessors in the directed
subgraph induced by the target neighbors of $Y$. The unique source
reaches every candidate, including the transit node that is an
ancestor of $Y$. Lean proves this ancestry implication under a
topological rank. The MAG mark then follows from ancestry and the
existing adjacency. The rule and Appendix B.6 use the unique
source. A vertex that comes last in the usual forward
topological order need not satisfy the conclusion.
[Theorem 5.9 and Appendix B.6](https://raw.githubusercontent.com/mlresearch/v306/main/assets/zhou26s/zhou26s.pdf#page=17)

## Outer endpoints in the printed R0 step

Appendix C, Algorithm 8, Phase III writes $X\to Y\leftarrow Z$ as
the result of the unshielded-collider step. Standard FCI R0 sets
the two heads at $Y$ and keeps the existing marks at $X$ and $Z$.
[Algorithm 8](https://raw.githubusercontent.com/mlresearch/v306/main/assets/zhou26s/zhou26s.pdf#page=20) ·
[Zhang (2008), R0](zhang-2008-fci-orientation-rules.md)

Take the observed graph $X\leftrightarrow Y\leftarrow Z$ and
target sets $\varnothing$ and $\{Z\}$. The augmented graph adds
only $F\to Z$. In this I-MAG, $X$ and $Z$ are marginally
m-separated, so the unshielded-collider test fires at $Y$. The
actual outer endpoint at $X$ is a head. Setting it to a tail
excludes this valid completion from $P_0$. The Lean fixture
`printed_r0_changes_outer_head` checks the augmentation,
separation, skeleton and marks. The one-line correction is
$X*\!\to Y \leftarrow\!*Z$, with both outer marks retained.

Appendix B.5 starts from sound initial marks, and Theorem 5.8
assumes exhaustive enumeration of valid completions. The printed
R0 update can break that premise before enumeration. Algorithm 7
does initialize each endpoint consensus from the first accepted
graph. Its later updates preserve agreement and turn dissent into
a circle.
[Appendix B.5](https://raw.githubusercontent.com/mlresearch/v306/main/assets/zhou26s/zhou26s.pdf#page=16) ·
[Algorithm 7](https://raw.githubusercontent.com/mlresearch/v306/main/assets/zhou26s/zhou26s.pdf#page=19)

## Realizability proof

For Lemma 5.3, the directed ancestry of the reconstructed ADMG
agrees with that of the original ADMG. Its directed MAG edges
represent original ancestry, and original directed edges occur
in the MAG. Both augmentations attach the same indicator arrows.
Each added bow has a raw inducing witness with heads at both ends.
Lemma 5.1 gives the head at the transit target $X$. A tail at
$Y$ on the same witness would imply that $Y$ is an ancestor of
$X$, contrary to $X$ being an ancestor of $Y$. In the proof's
concatenation step, the expanded witness can be treated as a
collider walk in the endpoint anterior graph. This accommodates
repeated vertices and suffices to imply the original adjacency.

The proof of Theorem 5.7 uses this reconstruction and the
single-witness argument in Corollary B.2. The construction as a
whole, the search and the exhaustive completion guarantee remain
outside the Lean checks in this record.
[Appendix B.2–B.5](https://raw.githubusercontent.com/mlresearch/v306/main/assets/zhou26s/zhou26s.pdf#page=14) ·
[2019 controlled soft-intervention characterization](kocaoglu-et-al-2019-controlled-soft-interventions.md)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | ICML 2026, PMLR 306 | Source comparison of Figure 1 and Appendix C, Algorithm 8 | `gpt-6.3-astra` | `persistent` | Phase III fixes tails at both outer endpoints of the unshielded triple. That is stronger than fixing arrowheads at the center alone. |
