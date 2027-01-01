# Henckel, Perković and Maathuis (2022), the O-set in a DAG

<!-- topic: Adjustment -->

[Paper index](../paper-checks.md)

> **Verified counterexample** · [Pruning example, variance comparison](#variance-comparison-in-the-pruning-example) · The asserted graphical variance ordering between $\{A,B,D\}$ and the empty set can reverse.

The DAG case of Definition 3.12 of [arXiv:1907.02435v2](https://arxiv.org/abs/1907.02435v2) defines the O-set as the parents of causal nodes outside the forbidden set. A causal node is a non-treatment vertex on a proper directed treatment-to-outcome path. The forbidden set contains the treatments and the descendants of the causal nodes. The journal article appeared in *Journal of the Royal Statistical Society: Series B*, 84(2), 579–599. [Publication](https://doi.org/10.1111/rssb.12451)

[DAGOSet.lean](../../OpenCausalScience/Papers/HenckelEtAl2022/DAGOSet.lean) defines `CausalNode`, `Forbidden` and `OSet` on finite DAGs. `causal_node_iff` proves that a vertex outside the treatment set is a causal node exactly when a treatment reaches it by a directed walk and it has a treatment-free directed suffix to an outcome. The prefix can start again at the last treatment on the walk. The proof assumes disjoint treatments and outcomes when the definition is applied to the paper's query domain.

This construction is used to prove the [forbidden-projection representation of the O-set](witte-et-al-2020-efficient-adjustment.md#the-o-set-in-the-forbidden-projection). The Lean statements here concern graph membership. The pruning, maximal-PDAG and linear-model variance results require additional proofs.

## Variance comparison in the pruning example

The closing paragraph of Example 3.11 attributes to Theorem 3.4 a variance comparison between $\{A,B,D\}$ and the empty set. The path $B\leftarrow C\to Y$ stays open given $X$, so the theorem's separation premise for that comparison fails. The journal version makes the same claim in Example 5 under Theorem 1. [arXiv:1907.02435v2, p. 12](https://arxiv.org/pdf/1907.02435v2#page=12) · [Journal edition, p. 589](https://www.research-collection.ethz.ch/server/api/core/bitstreams/210c3cfd-d414-4f2d-93a9-f0ffeb9506db/content#page=12)

Use Figure 2b and change only the coefficient of $D\to X$ from 1 to $1/4$ in Case (i). With independent standard Gaussian variables $A,C,D,\varepsilon_X,\varepsilon_B,\varepsilon_Y$, the equations are

$$
X=(A+D)/4+\varepsilon_X,\qquad B=A/2+C+\varepsilon_B,\qquad Y=2X+C+\varepsilon_Y.
$$

The proper noncausal path $X\leftarrow A\to B\leftarrow C\to Y$ is blocked at $B$ with empty conditioning and at $A$ given $\{A,B,D\}$, so both adjustment sets are valid. For the empty set, the residual variance of $Y$ given $X$ is $2$ and the variance of $X$ is $9/8$. For $\{A,B,D\}$, the residual variance of $X$ is $1$. With $A$ known, $B-A/2=C+\varepsilon_B$ leaves residual variance $1/2$ for $C$, hence $3/2$ for $Y$ given $X,A,B,D$. Equation (3) thus gives $16/9$ for the empty set and $3/2$ for $\{A,B,D\}$. [Variance formula](https://arxiv.org/pdf/1907.02435v2#page=7) · [Figure 2b](https://arxiv.org/pdf/1907.02435v2#page=8)

Algorithm 1 prunes $\{A,B,D\}$ to $\{A,B\}$ by testing $Y\perp D\mid X,A,B$. It prunes $\{A\}$, $\{D\}$ and $\{A,D\}$ to the empty set by the corresponding outcome-separation tests. [arXiv:1907.02435v2, Algorithm 1 and Example 3.11](https://arxiv.org/pdf/1907.02435v2#page=11)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-19 | [arXiv:1907.02435v2 and JRSS B 84(2)](https://arxiv.org/abs/1907.02435v2) | Definition 3.12, Theorems 3.9 and 3.13, Algorithm 1, Figure 2(b) and Table 2. Recomputed 12 variances and checked the pruning example against journal Example 5. | `gpt-6.2-sol` | `ultra` | [Paper record](henckel-et-al-2022-dag-o-set.md) |
| 2027-01-01 | arXiv 1907.02435v2 and JRSS B 84 | Source comparison of Example 3.11 and journal Example 5 | `gpt-6.3-astra` | `persistent` | Both versions discuss the variance ordering. The displayed B←C→Y path survives conditioning on X. The coefficient change belongs to the companion. |
