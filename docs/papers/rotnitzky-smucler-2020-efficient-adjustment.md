# Rotnitzky and Smucler (2020), efficient adjustment in a DAG

<!-- topic: Adjustment -->

[Paper index](../paper-checks.md)

## Finite-law variance comparison

Let $V(S)$ be the adjustment-score variance for a finite treatment contrast using covariates $S$. For $U=B\cup G$, Lemmas 4–5 compare $B$ with $U$ and $U$ with $G$. Theorem 6 combines the comparisons to give $V(G)\le V(B)$. The Lean results use rational outcomes and nonnegative rational weights with positive joint mass for each contrast arm in every represented $U$ cell. The weights sum to one when interpreting the score variance as a probability variance. Adjustment validity gives the interventional interpretation, and the paper supplies the influence-function and asymptotic results. [JMLR §5.1 and Appendix A.1](https://www.jmlr.org/papers/volume21/19-1026/19-1026.pdf#page=14)

- `supplementation_variance` proves that if treatment is conditionally independent of $G$ given $B$, then $V(B)-V(U)$ is the variance of the contrast of $Q_a$. Here $Q_a=(\mathbf{1}\{A=a\}/\pi_a(U)-1)\{b_a(U)-b_a(B)\}$, where $b_a$ is the arm-specific outcome regression and $\pi_a$ is the treatment propensity. The increment has mean zero given $U$ and is orthogonal to the outcome residual given $(A,U)$. [EfficientAdjustment.lean](../../OpenCausalScience/Papers/RotnitzkySmucler2020/EfficientAdjustment.lean)
- `deletion_variance` proves that if the outcome is conditionally independent of $B$ given $(A,G)$, then $V(U)-V(G)$ is the variance of the deletion increment. In arm $a$, the increment is $(Y-b_a(G))\{1/\pi_a(U)-1/\pi_a(G)\}$ and has mean zero given $(A,Y,G)$. `comparison_variance` adds the two increments. `comparison_variance_le` gives the inequality. [EfficientAdjustment.lean](../../OpenCausalScience/Papers/RotnitzkySmucler2020/EfficientAdjustment.lean)

### Printed contrast expansions

The Lean equalities use score increments. Equations (7)–(8) give the single-arm expansions. For a binary contrast, $\mathrm{Var}(Q_1-Q_0)$ subtracts $2\mathrm{Cov}(Q_1,Q_0)$. Substituting the negative covariance identity stated in Lemma 4 gives a **positive** $2E[\mathrm{Cov}(b_1(U),b_0(U)\mid B)]$ term in Lemma 4 and Theorem 6. In Lemma 5 the contrast variance difference is $V(U)-V(G)$, as in Equation (8) for one arm. In the binary expansions in Lemma 5 and Theorem 6, the term conditional on $A=1$ uses $1/\pi_1(U)$. These readings follow from the general score identities and the arm index in Equation (8). [JMLR pp. 14–17](https://www.jmlr.org/papers/volume21/19-1026/19-1026.pdf#page=14)

## D-separation and the O-set

`DAGComparison.comparison_variance_le` derives the two statistical premises from the global Markov property and the paper's d-separations (9)–(10). It separates $A$ from $G\setminus B$ given $B$, and the outcome $Y$ from $B\setminus G$ given $A\cup G$. Shared covariates are fixed within the conditioning cells, so $B$ and $G$ may overlap. The graph may have several treatment vertices and has one outcome vertex. [DAGComparison.lean](../../OpenCausalScience/Papers/RotnitzkySmucler2020/DAGComparison.lean)

`o_set_variance_le` uses the existing Henckel–Perković–Maathuis O-set defined by proper causal paths and proves that it excludes the treatment and outcome. The two d-separations remain premises. The Henckel et al. results cited by Theorem 7 assume the outcome descends from a treatment vertex. [Proposition E.1 and Lemmas E.4–E.5](https://arxiv.org/pdf/1907.02435v2#page=51) [DAGComparison.lean](../../OpenCausalScience/Papers/RotnitzkySmucler2020/DAGComparison.lean) · [DAGOSet.lean](../../OpenCausalScience/Papers/HenckelEtAl2022/DAGOSet.lean)


Theorem 7's printed statement omits that descendant condition. In the DAG $A\leftarrow X\to Y$, the O-set defined there is empty and $\{X\}$ is a valid adjustment set. For example, let $X$ be an observed fair bit and let $A$ and $Y$ each match $X$ with probability $3/4$, independently given $X$. Then $P(Y=1\mid A=1)=5/8$ while $P(Y=1\mid do(A=1))=1/2$, so empty adjustment fails. This example concerns the scope of Theorem 7. The Lean comparison assumes the two d-separations explicitly. [Theorem 7, p. 18](https://www.jmlr.org/papers/volume21/19-1026/19-1026.pdf#page=18)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | JMLR 21 (2020) and Henckel et al., arXiv 1907.02435v2 | Source comparison of Lemmas 4–5, Theorems 6–7 and Appendix E of the cited paper | `gpt-6.3-astra` | `persistent` | The comparison combines two variance inequalities. The graphical result retains the two separation premises and the outcome-descendant qualification. |
