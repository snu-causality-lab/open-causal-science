# Anand et al. (2025), orientation in CLOC

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)

> **Verified discrepancy** · [R0 and Algorithm 2](#r0-and-algorithm-2) · Adding the middle block can open an external collider while the middle block points to an endpoint.
> **Verified discrepancy** · [R5 and Algorithm 3](#r5-and-algorithm-3) · The global CI query can produce a connection mark whose block is not a child of the middle block, as required by Definition 6.

Tara Anand, Adèle Ribeiro, Jin Tian, George Hripcsak, and Elias Bareinboim,
*Causal Discovery over Clusters of Variables in Markovian Systems*,
NeurIPS 2025. The checks follow the proceedings PDF (DOI
10.52202/085713-2904).
[Proceedings](https://proceedings.neurips.cc/paper_files/paper/2025/hash/7d998ff3e6ecce821986c9dd876be9bc-Abstract-Conference.html)

[OrientationExamples.lean](../../OpenCausalScience/Papers/AnandEtAl2025/OrientationExamples.lean)
evaluates each cluster query by expanding its blocks and testing separation
on the micro-DAG. The oracle reading uses exact conditional independences,
as under faithfulness to the micro-DAG. Definition 7 rules out directed
cycles in the quotient. Lean checks the microvertex and quotient orders in
all three examples.
[Definition 7](https://proceedings.neurips.cc/paper_files/paper/2025/file/7d998ff3e6ecce821986c9dd876be9bc-Paper-Conference.pdf#page=6) · [Definition 11](https://proceedings.neurips.cc/paper_files/paper/2025/file/7d998ff3e6ecce821986c9dd876be9bc-Paper-Conference.pdf#page=8)

## Figure 4(a)

In the published micrograph, $Z_3\to Y_1$ supplies the quotient edge
$Z\to Y$. Both $Z_1$ and $Z_3$ point into $Z_2$, which points to $W_1$.
The checks compute separation of $X,Y$ given nothing and given the whole
$Z$ block. Conditioning on $W$ opens the collider at $Z_2$. Conditioning
on the singleton $R$ also connects $X,Y$, through the separate collider
at $R_1$. These are the contrasts used by the caption's R0 and R5
applications. CGA's Figure 4(a) regression uses the same micrograph.
[Figure 4 and caption](https://proceedings.neurips.cc/paper_files/paper/2025/file/7d998ff3e6ecce821986c9dd876be9bc-Paper-Conference.pdf#page=8)

## R0 and Algorithm 2

Definition 2 and Algorithm 2, lines 8–10, use a separating set $S$ for
an unshielded triple $X-Z-Y$. They classify its arc as
conditionally connecting when $Z\notin S$ and adding $Z$ makes $X,Y$
dependent. The pseudocode takes the first separating set it finds and
leaves search order unspecified. R0 then directs both edges into $Z$.
Lemma 1 and Appendix B justify the orientation by inferring a micro-path
through the middle block from the CI contrast.
[Definition 2](https://proceedings.neurips.cc/paper_files/paper/2025/file/7d998ff3e6ecce821986c9dd876be9bc-Paper-Conference.pdf#page=4) ·
[R0 and Algorithm 2](https://proceedings.neurips.cc/paper_files/paper/2025/file/7d998ff3e6ecce821986c9dd876be9bc-Paper-Conference.pdf#page=9) ·
[Appendix B, Lemma 1](https://proceedings.neurips.cc/paper_files/paper/2025/file/7d998ff3e6ecce821986c9dd876be9bc-Paper-Conference.pdf#page=14)

The finite witness uses $Z=\{z_1,z_2,z_3,z_4\}$ and singleton blocks
$X,F,C,Y$. Its arrows are $x\to c$, $f\to c$, $f\to y$, $c\to z_1$,
$z_2\to y$, $x\to z_3$, and $f\to z_4$. The triple is unshielded,
the empty set separates its endpoints, and conditioning on $Z$ opens
$x\to c\leftarrow f\to y$ via the descendant $z_1$ of $c$.
The quotient has $Z\to Y$, the reverse of the R0 proposal $Y\to Z$.
This checks the literal global CI premise with the empty set as the
selected separator. Requiring a path-local activation would change that
premise. A theorem for the full marked representation, including its
faithfulness definition, remains separate from these checks.

## R5 and Algorithm 3

R5 uses a never-connecting or conditionally-connecting arc, a free
$Z-W$ edge, and no $X-W$ or $Y-W$ adjacency. Its connection mark contains
$W$. Definition 6 requires child clusters of $Z$ with a collider witness
on a corresponding micro-path. Algorithm 3, lines 8–14, learns a mark
from dependence given $S\cup D$ for a nonempty subset $D$ of the
undirected neighbors. The observed dependence can be caused by a
different path.
[Definition 6](https://proceedings.neurips.cc/paper_files/paper/2025/file/7d998ff3e6ecce821986c9dd876be9bc-Paper-Conference.pdf#page=6) ·
[Algorithm 3](https://proceedings.neurips.cc/paper_files/paper/2025/file/7d998ff3e6ecce821986c9dd876be9bc-Paper-Conference.pdf#page=9) ·
[R5 and Appendix B](https://proceedings.neurips.cc/paper_files/paper/2025/file/7d998ff3e6ecce821986c9dd876be9bc-Paper-Conference.pdf#page=17)

Take singleton blocks $X,Y,H$, $W=\{w_1,w_2\}$ and
$Z=\{z_1,z_2,z_3\}$. The arrows are $x\to h$, $y\to h$, $h\to w_1$,
$w_2\to z_3$, $x\to z_1$, and $y\to z_2$.
Lean checks that $X,Y$ are separated both marginally and given $Z$,
that $\{H\}$ is the unique smallest separator of $W$ from each endpoint,
and that conditioning on $W$ connects $X,Y$. The other unshielded triple
containing $Z-W$ has endpoints $H,Z$ and a unique smallest separator
$\{X,Y\}$. Adding the middle block preserves separation in all three
triples containing $Z-W$. Here $D=\{W\}$ triggers Algorithm 3 via the
collider at $h$. The quotient has $W\to Z$ and no edge out of $Z$, so the learned
mark lacks Definition 6's child-cluster premise. This isolates the
problem in learning the mark from that query. The logical orientation
premise with a genuine Definition 6 mark and completeness of the full
procedure are outside the finite check.

CGA records orientation candidates and applies additional guards.
These examples check the graph facts used by its regressions. Verification
of its search, guards, and the orientation closure of CLOC remains separate.
