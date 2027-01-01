# Anand et al. (2026), causal discovery over clusters with latent confounding

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)

The Lean checks follow the authors' May 2026 technical report R-149,
*Causal Discovery over Clusters of Variables in Non-Markovian Systems*.
The NeurIPS manuscript uses the title *Causal Discovery over Clusters of
Variables with Latent Confounding*. Its Definition 2.1, AR2–AR3 and
main-text R1 use the same premises considered here. R-149 runs R0–R8
in one closure step. The conference manuscript saturates R0 before
R1–R8.
[Report R-149](https://causalai.net/r149.pdf) ·
[NeurIPS manuscript](https://openreview.net/forum?id=SoPlIu3TgX)

R-149 PDF SHA-256 is
`fc0e6cb02392ff25f0b512cdc7c868448183a1df779864f7e8e5a27233a1f8fd`.

[SeparatorsAndR1.lean](../../OpenCausalScience/Papers/AnandEtAl2026/SeparatorsAndR1.lean)
uses the micrograph's m-separation over entire blocks. Each example has
nonempty blocks and an acyclic directed quotient, as required by Definition 2.2.

## Minimal separators and independence arcs

Definition 2.1 labels an unshielded triplet using a minimal separator
for its outer blocks. A separator containing the middle block gives a
marginally-connecting arc. If the middle block is absent and adding it
preserves separation, Definition 2.1 gives a never-connecting arc.
AR2 checks membership, and AR3 labels the triplets left unmarked after
AR1 and AR2. Algorithm 1 stores the first separator it finds and leaves
the search order unspecified.
[Definition 2.1](https://causalai.net/r149.pdf#page=3) ·
[AR1–AR3](https://causalai.net/r149.pdf#page=7) ·
[Algorithm 1](https://causalai.net/r149.pdf#page=9)

- With $B=\{b_1,b_2\}$, the edges are $a\to b_1\to d\to c$
  and $b_2\to c$. `equal_size_separator_ambiguity` checks that
  the unshielded $A-B-C$ has two inclusion-minimal separators
  $\{B\}$ and $\{D\}$. They give marginally-connecting and
  never-connecting arcs respectively.
- Adding $a\to f\to d$ gives `unequal_size_separator_ambiguity`.
  The separators minimal by inclusion are $\{D\}$ and $\{B,F\}$.
  They again disagree. The one-block minimum alone misses the disagreement.

Causal Graph Algorithms (CGA) reports both classifications and leaves
the arc unset. The regressions are in `tests/python/test_cluster_lccloc.py`.

## R1 on the CI skeleton after R0

The example supplies the observable inputs to R1 after singleton R0.
The proposed $Z\to Y$ conflicts with micro-ancestry. The path-based
arc and other marks of the completed αC-MAG need separate checks.

Main-text R1 takes $X\;*\!\to Z\;\circ\!-\!*\;Y$, nonadjacent
$X,Y$, and a marginally-connecting arc on $X,Z,Y$. It concludes
$Z\to Y$. Appendix D also lists the always-connecting case. The
example uses the marginal premise common to both versions.
[Main-text R0 and R1](https://causalai.net/r149.pdf#page=8) ·
[Appendix D](https://causalai.net/r149.pdf#page=26)

In the example, $K=\{k_1,u,v\}$ and $X,Z,Y,W$ are singletons.
The micrograph has $x\to k_1\to y$, $x\leftrightarrow z\leftarrow w$,
$w\to y$, $z\leftrightarrow u\to y$, and $z\to v\leftrightarrow y$.
`r1_admissible_quotient` checks a topological order.
`r0_seed_for_r1` checks that $X,W$ have only the empty separator and
conditioning on $Z$ connects them. The singleton R0 supplies the arrowhead
on $X\;*\!\to Z$. `r1_marks_after_r0` checks that the $Z$ end of $Z-Y$
is still a circle. `r1_skeleton_and_arc` checks that $Z,Y$ have
no separator, $X,Y$ have only $\{W,Z,K\}$ as a separator, and removal
of $Z$ opens their connection. These are the observable R1 premises
on the CI skeleton after R0.

`r1_primitive_inducing_path_witness` checks two paths analogous to
$Z,K,Y$. The path through $v$ has a collider and the path through $u$
has an interior ancestor of $y$. `r1_no_xy_collider_walk` rules out
a collider-only micro-walk from $x$ to $y$.
`r1_ancestry_obstruction` proves that neither singleton $z,y$ is ancestral
to the other.
[Definitions 3.1 and 3.3](https://causalai.net/r149.pdf#page=5)

Definition 3.3, step 3(b)(ii), assigns arcs for newly induced
adjacencies using restricted paths. In this graph the unconditionally
open $x\to k_1\to y$ path bypasses $Z$, while conditioning on $Z$
opens $x\leftrightarrow z\leftarrow w\to y$. The path-based arc uses
a different conditioning contrast from the global separator. The local
bidirected reading $Z\leftrightarrow Y$ must also be reconciled with
$Z\to K\to Y$ using Definition 3.4 and the separation marks. CGA
leaves the R1 edge unoriented.
[Definition 3.3](https://causalai.net/r149.pdf#page=5) ·
[Definition 3.4](https://causalai.net/r149.pdf#page=6) ·
[Appendix B.2](https://causalai.net/r149.pdf#page=15)

The separation, equivalence and full algorithmic soundness theorems
are general claims beyond these finite examples. The report conjectures
completeness.
[Theorem 2.4](https://causalai.net/r149.pdf#page=5) ·
[Theorem 3.8](https://causalai.net/r149.pdf#page=6) ·
[Theorem 4.4](https://causalai.net/r149.pdf#page=9)

From the Open Causal Science repository root, run

```sh
lake build OpenCausalScience.Papers.AnandEtAl2026.SeparatorsAndR1
```

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | R-149 (May 2026) and OpenReview SoPlIu3TgX | Source comparison of Definition 2.1, R1 and the order of closure | `gpt-6.3-astra` | `persistent` | R-149 iterates R0–R8 together. The conference text exhausts R0 first. The example tests a local orientation premise. |
