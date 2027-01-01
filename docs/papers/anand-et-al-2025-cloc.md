# Anand et al. (2025), orientation in CLOC

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)

> **Verified discrepancy** · [R0 and Algorithm 2](#r0-and-algorithm-2) · Adding the middle block can open an external collider while the middle block points to an endpoint.
> **Verified discrepancy** · [Algorithm 3 connection marks](#r5-and-algorithm-3) · The global CI query can add a block that fails Definition 6's child requirement.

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
Lean finds $X,Y$ separated both marginally and given $Z$. Conditioning
on $W$ opens the collider at $Z_2$. Conditioning on singleton $R$ opens
the separate collider at $R_1$. The Causal Graph Algorithms (CGA) tests
in `tests/python/test_cluster_cloc.py` include the same micrograph.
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
[Appendix B, Lemma 1](https://proceedings.neurips.cc/paper_files/paper/2025/file/7d998ff3e6ecce821986c9dd876be9bc-Paper-Conference.pdf#page=13)

The finite witness uses $Z=\{z_1,z_2,z_3,z_4\}$ and singleton blocks
$X,F,C,Y$. Its arrows are $x\to c$, $f\to c$, $f\to y$, $c\to z_1$,
$z_2\to y$, $x\to z_3$, and $f\to z_4$. The triple is unshielded,
the empty set separates its endpoints, and conditioning on $Z$ opens
$x\to c\leftarrow f\to y$ via $c\to z_1$. No simple $X$–$Y$ path can
pass through $Z$ because its microvertices are leaves. The quotient has
$Z\to Y$, opposite the proposal $Y\to Z$ from the empty separator.
This checks Algorithm 2's global test. The path-local inference in
Lemma 1 and faithfulness to the full αC-DAG require separate justification.

## R5 and Algorithm 3

With the empty separator selected, the example produces an Algorithm 3
candidate whose mark fails Definition 6. R5 requires an undirected
$Z-W$, absent $X-W$ and $Y-W$ adjacencies, and a never-connecting or
conditionally-connecting arc marked by a set containing $W$.
Definition 6 requires child blocks of $Z$ and a collider witness on a
path through the triplet. Algorithm 3, lines 8–14, assigns a mark
from dependence given $S\cup D$ for nonempty subsets of undirected neighbors.
[Definition 6](https://proceedings.neurips.cc/paper_files/paper/2025/file/7d998ff3e6ecce821986c9dd876be9bc-Paper-Conference.pdf#page=6) ·
[Algorithm 3](https://proceedings.neurips.cc/paper_files/paper/2025/file/7d998ff3e6ecce821986c9dd876be9bc-Paper-Conference.pdf#page=9) ·
[R5 and Appendix B](https://proceedings.neurips.cc/paper_files/paper/2025/file/7d998ff3e6ecce821986c9dd876be9bc-Paper-Conference.pdf#page=17)

Take singleton blocks $X,Y,H$, $W=\{w_1,w_2\}$ and
$Z=\{z_1,z_2,z_3\}$. The arrows are $x\to h$, $y\to h$, $h\to w_1$,
$w_2\to z_3$, $x\to z_1$, and $y\to z_2$.
Both $\varnothing$ and $\{Z\}$ separate $X,Y$. With $S=\varnothing$,
the arc is never-connecting, and conditioning on $D=\{W\}$ opens
$x\to h\leftarrow y$ through $h\to w_1$. The quotient has $W\to Z$
with no outgoing edge from $Z$. With $S=\{Z\}$, the arc is marginally
connecting and Algorithm 3 skips the arc.

For the unshielded triples containing $Z-W$, the unique smallest
separators for $(X,W)$, $(Y,W)$, and $(H,Z)$ are $\{H\}$, $\{H\}$,
and $\{X,Y\}$, respectively. Adding each triple's middle block
preserves separation. These checks show that the unshielded R0 tests
leave $Z-W$ undirected. The full orientation closure and R5 with a
genuine Definition 6 mark are separate proof obligations.

From the Open Causal Science repository root, run

```sh
lake build OpenCausalScience.Papers.AnandEtAl2025.OrientationExamples
```

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | NeurIPS 2025 | Source comparison of Definitions 2 and 6, rules R0 and R5, Algorithms 2–3 | `gpt-6.3-astra` | `persistent` | The child condition belongs to the definition. A global dependence test alone does not check it. The examples concern the specified separator. |
