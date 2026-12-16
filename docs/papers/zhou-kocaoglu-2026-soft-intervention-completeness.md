# Zhou and Kocaoglu (2026), towards completeness under known soft targets

<!-- topic: Interventions -->

[Paper index](../paper-checks.md)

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

The proof takes the I-MAG adjacency-to-inducing-path correspondence as
input. Algorithms 1–2, the I-FCI closure in Figure 1(d), and Rules 10–11
are outside this check.
[2019 controlled soft-intervention characterization](kocaoglu-et-al-2019-controlled-soft-interventions.md)
