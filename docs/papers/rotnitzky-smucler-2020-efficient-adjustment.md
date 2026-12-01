# Rotnitzky and Smucler (2020), efficient adjustment in a DAG

<!-- topic: Adjustment -->

[Paper index](../paper-checks.md)

Lemmas 4–5 and Theorem 6 compare the influence-function variances for time-independent adjustment sets. Adding precision variables preserves the treatment propensity given the original covariates. Deleting overadjustment variables preserves the conditional outcome regression given treatment and the retained covariates. Theorem 6 compares two candidate sets $B$ and $G$ through their union. [JMLR 21(188), §5.1 and Appendix A.1](https://jmlr.org/papers/v21/19-1026.html)

## Finite-law variance comparison

`EfficientAdjustment.supplementation_variance` proves the contrast identity of Lemma 4. The variance for the original covariates equals the variance for the enlarged set plus the variance of the linear contrast of $Q_a$. For arm $a$, $Q_a$ is the change in outcome regression $b_a(G\cup B)-b_a(B)$ multiplied by $\mathbf{1}\{A=a\}/\pi_a(G\cup B)-1$, where $b_a$ is the conditional outcome mean and $\pi_a$ is the treatment propensity. In each enlarged covariate cell, the increment has conditional mean zero. The adjusted outcome residual is orthogonal to the increment by conditioning on treatment and the enlarged set. [EfficientAdjustment.lean](../../OpenCausalScience/Papers/RotnitzkySmucler2020/EfficientAdjustment.lean)

`EfficientAdjustment.deletion_variance` proves the full-minus-reduced variance identity from the projection in Appendix A.1. On treatment arm $a$, the score difference is $(Y-b_a(G))$ times the difference of inverse propensities for $G\cup B$ and $G$. It has conditional mean zero given treatment, outcome, and $G$. `EfficientAdjustment.comparison_variance` adds both variance increments, and `EfficientAdjustment.comparison_variance_le` gives the resulting inequality. The equalities use the score-increment form, with the conditional variance expressions in equations (7)–(8) providing further expansions. [EfficientAdjustment.lean](../../OpenCausalScience/Papers/RotnitzkySmucler2020/EfficientAdjustment.lean)

The checked laws have finite support with nonnegative rational weights, rational outcomes, and positive joint mass for every treatment level in the contrast in each represented $G\cup B$ cell. The variance parameter is the variance of the adjustment score in the normalized probability case. A singleton contrast of coefficient one selects a treatment-specific mean, and the two coefficients $1$ and $-1$ give the binary treatment contrast. These statements compare the variance functional under the stipulated independences. Its interventional interpretation uses adjustment validity, and the estimator interpretation uses the paper's influence-function and asymptotic results.

## D-separation and the O-set

`DAGComparison.comparison_variance_le` uses the global Markov property to derive the statistical premises from equations (9)–(10). The treatment block $A$ is d-separated from $G\setminus B$ given $B$, and the outcome $Y$ is d-separated from $B\setminus G$ given $A\cup G$. It allows overlapping covariate sets by showing that coordinates shared with the conditioning set can be reconstructed inside each conditioning cell. The DAG has a single outcome vertex and a possibly joint treatment block. [DAGComparison.lean](../../OpenCausalScience/Papers/RotnitzkySmucler2020/DAGComparison.lean)

`DAGComparison.o_set_variance_le` specializes the comparison to the existing `HenckelEtAl2022.DAGOSet.OSet`. Lean proves that the O-set excludes the treatment and outcome vertices. The two comparison separations are premises. Theorem 7 in the paper obtains them for all valid competitors from Henckel, Perković and Maathuis, and uses a separate adjustment-validity result for the O-set. [DAGComparison.lean](../../OpenCausalScience/Papers/RotnitzkySmucler2020/DAGComparison.lean) · [DAGOSet.lean](../../OpenCausalScience/Papers/HenckelEtAl2022/DAGOSet.lean)
