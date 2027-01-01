# Mokhtarian et al. (2023), experiment design for cyclic and acyclic causal models

<!-- topic: Experimental design -->

[Paper index](../paper-checks.md)

> **Verified discrepancy** · [Figure 5(c) and Example 6](#figure-5-and-examples-57) · Algorithm 1 with the four experiments of Example 5 returns the 18 arrows of Figure 5(a). The additional arrows in Figure 5(c) are obtained with twelve separate singleton experiments.

The paper studies fully observed simple SCMs and independently randomized full-support hard interventions. Its two scenarios identify population CI with d-separation or σ-separation in each regime. Stage 1 learns reachability and strongly connected components (SCCs). Stage 2 designs interventions from those components and uses additional CI queries to identify direct arrows. [JMLR version of record](https://jmlr.org/papers/v24/22-1425.html)

## Reachability and strong components

[CyclicExperimentDesign.lean](../../OpenCausalScience/Papers/MokhtarianEtAl2023/CyclicExperimentDesign.lean) proves Corollary 32 in `corollary32_reachability` and `corollary32_strong_components`. The premises express Lemma 30's inclusions. Every true arrow is an arrow of the intermediate graph $H$, and each arrow of $H$ goes from a vertex to one of its true descendants. Replacing every step of a directed walk in $H$ by the corresponding true directed walk gives the reverse inclusion of reachability relations. Two vertices are in the same SCC precisely when they reach each other.

## Figure 5 and Examples 5–7

`figure5_colored_batches` calculates the four target sets from the stated coloring using Eq. (5). `figure5_colored_stage_one` uses the arrows of panel (a) and observational adjacencies of panel (b). For each targeted source, it computes reachability after deleting the incoming arrows at all targeted vertices. The resulting $H$ has the 18 true arrows. `figure5_x2_out_neighbors` checks that $D_{X_2}=\{X_3,Y_2\}$. Both regimes targeting $X_2$ also target $X_4$, so the path $X_2\to X_3\to X_4\to X_1$ is cut. Example 6 lists $X_1$ and $Y_1$ as two further out-neighbors.

`figure5_singleton_stage_one` calculates the result for twelve additional regimes, each targeting one vertex separately. This yields the 18 true arrows, their twelve within-component reversals, and the six directed edges corresponding to the virtual adjacencies of panel (b). These are the arrows shown in panel (c). The two batches give the same three SCCs. `figure5_strong_components` checks the SCCs for the colored batch, and `figure5_lifted_batches` calculates exactly the four lifted targets of Example 7. [JMLR §5 and Figure 5](https://jmlr.org/papers/volume24/22-1425/22-1425.pdf#page=16)

## Acyclic graphs with a skeleton supergraph

Remark 33 permits a skeleton supergraph, including the complete graph when observational information is unavailable. The $H=G$ shortcut of Remark 34 uses the exact observational skeleton in the acyclic case. `acyclic_supergraph_shortcut` uses $A\to B\to C$ and the complete undirected supergraph. Under the colored batch, $H$ also contains $A\to C$ while remaining acyclic. With an arbitrary supergraph, the lifted batch for singleton SCCs contains the empty target set, allowing Stage 2 to query observational CI to distinguish direct arrows from descendant shortcuts. [JMLR Remarks 33–34](https://jmlr.org/papers/volume24/22-1425/22-1425.pdf#page=17)

The finite checks use the directed reachability characterization of Lemma 29 as the Stage 1 oracle. The general passage from the probabilistic assumptions to the two inclusions of Lemma 30, and the Stage 2 parent characterization in Lemmas 38–39, remain to be formalized.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | JMLR 24 (2023), 22-1425 | Source comparison of Algorithm 1, Figure 5 and Examples 5–7 | `gpt-6.3-astra` | `persistent` | The text links Example 6 to the four experiments in Example 5. The companion distinguishes these from twelve singleton interventions. |
