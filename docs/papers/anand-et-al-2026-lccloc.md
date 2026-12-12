# Anand et al. (2026), causal discovery over clusters with latent confounding

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)

The Lean checks follow the authors' May 2026 technical report R-149,
*Causal Discovery over Clusters of Variables in Non-Markovian Systems*.
The NeurIPS manuscript uses the title *Causal Discovery over Clusters of
Variables with Latent Confounding*. Its Definition 2.1, AR2–AR3 and
main-text R1 use the same premises considered here.
[Report R-149](https://causalai.net/r149.pdf) ·
[NeurIPS manuscript](https://openreview.net/forum?id=SoPlIu3TgX)

R-149 PDF SHA-256 is
`fc0e6cb02392ff25f0b512cdc7c868448183a1df779864f7e8e5a27233a1f8fd`.

[SeparatorsAndR1.lean](../../OpenCausalScience/Papers/AnandEtAl2026/SeparatorsAndR1.lean)
uses the micrograph's m-separation over entire blocks. Each example has
nonempty blocks and an acyclic directed quotient, as required by Definition 2.2.

## Minimal separators and independence arcs

Definition 2.1 labels an unshielded triplet using a minimal separator
for its outer blocks. AR2 gives a marginally-connecting arc when the
middle block is in that separator. AR3 gives a never-connecting arc
when the middle block is absent and adding it leaves the endpoints
separated. Algorithm 1 stores the first separator it finds.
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

The label is determined once a separator has been fixed. CGA reports
the disagreement and leaves the arc unset.

## R1 after a singleton R0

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
`r1_ancestry_obstruction` proves neither singleton $z,y$ is ancestral
to the other. The proposed $Z\to Y$ direction would disagree with
the micrograph's ancestry.
[Definitions 3.1 and 3.3](https://causalai.net/r149.pdf#page=5)

Definition 3.3, step 3(b)(ii), assigns arcs for newly induced adjacencies
using restricted paths and marginal or middle-conditioned separation.
Algorithm 1 uses a global separator. The path-based arc needs a separate
check before treating the working R1 premise as an arc of an αC-MAG.

The local bidirected reading $Z\leftrightarrow Y$ must be reconciled
with the projected $Z\to K\to Y$ under Definition 3.4's ancestrality and
the separation marks in Appendix B.2. In particular, an extended path
through $W$ needs separate analysis. The checked result is at the
CI-skeleton stage and leaves the full annotated construction open.
CGA leaves the edge unoriented.
[Definitions 3.3–3.4](https://causalai.net/r149.pdf#page=5) ·
[Appendix B.2](https://causalai.net/r149.pdf#page=15)

The separation, equivalence and full algorithmic soundness theorems
are general claims beyond these finite examples. The report conjectures
completeness.
[Theorem 2.4](https://causalai.net/r149.pdf#page=5) ·
[Theorem 3.8](https://causalai.net/r149.pdf#page=6) ·
[Theorem 4.4](https://causalai.net/r149.pdf#page=9)

```sh
lake build OpenCausalScience.Papers.AnandEtAl2026.SeparatorsAndR1
```
