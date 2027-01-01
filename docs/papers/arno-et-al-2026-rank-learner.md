# Arno et al. (2026), Rank-Learner

<!-- topic: Treatment effect estimation -->

[Paper index](../paper-checks.md)

Henri Arno, Dennis Frauen, Emil Javurek, Thomas Demeester and Stefan
Feuerriegel, *Rank-Learner: Orthogonal Ranking of Treatment Effects*, ICML
2026, PMLR 306, pp. 3600–3632. The proceedings PDF has SHA-256
`ee9e9148a835754d94a951efa2bf4568ec1faa1a4105eb4ce5639152ed7ae473`.
The implementation checks use the authors' public revision `0ef9b6d`.
[Proceedings](https://proceedings.mlr.press/v306/arno26a.html) ·
[Code](https://github.com/henriarnoUG/rank-learner/tree/0ef9b6d3bac6678a020ea13897648bd74430d5ac)

## Orthogonality and the population minimizers

Theorem 5.1 concerns the raw pseudo-label in Eqs. (12)–(15). In each covariate
stratum, let $e_0,\mu^0_1,\mu^0_0$ be the true propensity and outcome means.
Under the paper's causal identification assumptions the true effect is
$\tau^0=\mu^0_1-\mu^0_0$. The mean of the AIPW score with working nuisances
$e,\mu_1,\mu_0$ obeys the exact identity

$$
\mathbb E[\phi_\eta\mid X]-\tau^0
=(e-e_0)\left(\frac{\mu_1-\mu^0_1}{e}
+\frac{\mu_0-\mu^0_0}{1-e}\right).
$$

Lean proves the conditional identity and differentiates it along simultaneous
propensity and outcome perturbations at the truth. The derivative of the
soft target $\sigma((\tau(X)-\tau(X'))/\kappa)$ cancels the derivative of the
correction in the conditional mean of the raw pseudo-label. Because the
logit loss is affine in its label, that conditional mean suffices for the
population loss. `mixed_population_derivative_zero` verifies the zero mixed
derivative of the complete weighted sum over real-valued, finite covariate
strata with fixed masses and overlap. [Lean proof](../../analysis/OpenCausalScienceAnalysis/Estimation/RankLearner.lean)

For Theorem 5.2, the raw correction has conditional mean zero at the true
nuisances. Each pair's logistic loss is strictly minimized at margin
$(\tau^0(x)-\tau^0(x'))/\kappa$. Every pair in the finite positive-mass
support enters the population risk, so `population_minimizers` characterizes
all unrestricted minimizers as $g(x)=\tau^0(x)/\kappa+c$ on that support.
A fixed positive $\kappa$ fixes the scale of the recovered CATE gaps.
[Lean proof](../../analysis/OpenCausalScienceAnalysis/Estimation/RankLearner.lean)

## Clipping can reverse the population order

Appendix E.4 and the code clip pseudo-labels to the unit interval. Clipping
can change the conditional mean even with the true nuisances. Take two
covariate strata, each with positive mass and known propensity $1/2$.
In the lower-effect stratum both outcomes are zero. In the higher-effect
stratum the control outcome is zero and the treated outcome is
$\tau^0+U$, with $U=-1$ with probability $4/5$ and $U=4$ otherwise,
independently of assignment. With $\kappa=1/2$ and
$\tau^0=(1/2)\log(3/2)>0$, the true soft label for the higher-minus-lower
pair is $3/5$. The residual is zero on control observations and $2U$ on
treated observations.

| Higher-stratum observation | Probability | Raw label | Clipped label |
| --- | ---: | ---: | ---: |
| Control | $1/2$ | $3/5$ | $3/5$ |
| Treated, $U=-1$ | $2/5$ | $-9/25$ | $0$ |
| Treated, $U=4$ | $1/10$ | $111/25$ | $1$ |
| Conditional mean | | $3/5$ | $2/5$ |

The reverse pair uses complementary labels. The diagonal pairs have
margin zero for every scoring function. The unique minimizing
cross-stratum margin therefore changes from positive to negative.
`clipping_reverses_pair` checks the exact means and
`clip_label_complement` checks the symmetry.
[Lean example](../../OpenCausalScience/Papers/ArnoEtAl2026/Clipping.lean) ·
[Training labels](https://github.com/henriarnoUG/rank-learner/blob/0ef9b6d3bac6678a020ea13897648bd74430d5ac/library/data_utils.py#L123-L132)

Adding $s$ to the higher stratum's treatment response nuisance also adds
$s$ to the plug-in CATE gap. The two treated labels stay clipped in a
neighborhood of zero. The control label has derivative $12/25$ and weight
$1/2$, so the derivative of the clipped mean is $6/25$.
`clipped_mixed_derivative_nonzero` verifies the resulting $-6/25$ mixed
derivative of the clipped pair's loss in the unit margin direction.
Appendix F.3.3 reports an empirical sensitivity diagnostic on one synthetic
design. Its evidence concerns the perturbations used there.
[Lean proof](../../analysis/OpenCausalScienceAnalysis/Estimation/RankLearner.lean)

## Validation and test evidence

The synthetic and semi-synthetic evaluation scores a fixed held-out set
using the simulator's CATE and potential-outcome means. Stage two uses
covariates and observed-data pseudo outcomes. Criteo removes held-out rows
before introducing training confounding and uses held-out treatment
assignments and observed visits in its AUUC. [Sample splitting](https://github.com/henriarnoUG/rank-learner/blob/0ef9b6d3bac6678a020ea13897648bd74430d5ac/library/data_utils.py#L16-L46) ·
[Oracle scoring](https://github.com/henriarnoUG/rank-learner/blob/0ef9b6d3bac6678a020ea13897648bd74430d5ac/library/eval_utils.py#L78-L109) ·
[Criteo split](https://github.com/henriarnoUG/rank-learner/blob/0ef9b6d3bac6678a020ea13897648bd74430d5ac/experiments/criteo/data/criteo.ipynb#L131-L154) ·
[Criteo scoring](https://github.com/henriarnoUG/rank-learner/blob/0ef9b6d3bac6678a020ea13897648bd74430d5ac/experiments/criteo/evaluation.ipynb#L241-L258)

- Stage-two training and validation use the same fitted nuisance models.
  Joint misspecification can bias validation AUTOC and influence early
  stopping, even on distinct units.
  `shared_dr_score_can_reverse_order` checks a pair with true effects
  $(0,1)$ and conditional DR means $(2,1)$ under shared wrong nuisances.
  Use an independently generated oracle calibration split in simulations
  or a randomized calibration sample with known propensities.
  [Stage two](https://github.com/henriarnoUG/rank-learner/blob/0ef9b6d3bac6678a020ea13897648bd74430d5ac/experiments/rankers/rankers.ipynb#L211-L231) ·
  [Validation score](https://github.com/henriarnoUG/rank-learner/blob/0ef9b6d3bac6678a020ea13897648bd74430d5ac/library/training.py#L235-L299)
- The released synthetic generator rescales the propensity to $(0.2,0.8)$
  and uses different propensity and baseline-outcome covariates from
  Appendix E.1. The Criteo generator sums all twelve features where
  Appendix E.3 specifies the five most predictive features. The release
  provides checked-in configurations and test-scoring code. A run manifest
  with the exact generator, raw-data and split hashes, configuration,
  checkpoints and row-level scores would establish which revision produced
  each published table.
  [Synthetic generator](https://github.com/henriarnoUG/rank-learner/blob/0ef9b6d3bac6678a020ea13897648bd74430d5ac/data/synthetic.ipynb#L37-L69) ·
  [Criteo confounding generator](https://github.com/henriarnoUG/rank-learner/blob/0ef9b6d3bac6678a020ea13897648bd74430d5ac/experiments/criteo/data/criteo.ipynb#L54-L79)
- The semi-synthetic generators fit means and standard deviations on the
  entire covariate pool before generating outcomes and splitting. Future
  test covariates therefore affect training preprocessing and the simulated
  outcome mechanism. The dependency follows from the preprocessing order.
  Set these constants on a separate development pool and then generate
  training and test outcomes with the frozen mechanism.
  [CPS](https://github.com/henriarnoUG/rank-learner/blob/0ef9b6d3bac6678a020ea13897648bd74430d5ac/data/cps.ipynb#L175-L213) ·
  [MIMIC](https://github.com/henriarnoUG/rank-learner/blob/0ef9b6d3bac6678a020ea13897648bd74430d5ac/data/mimic.ipynb#L417-L441) ·
  [MovieLens](https://github.com/henriarnoUG/rank-learner/blob/0ef9b6d3bac6678a020ea13897648bd74430d5ac/data/movielens.ipynb#L270-L296)

In Criteo, positive-class weighted BCE with weight $w$ targets
$w p/(1-p+w p)$ for event probability $p$. The released T-learner ranks by
the difference of the two direct sigmoid outputs from these weighted fits.
That difference can change the CATE ordering. The same outputs enter the
Rank-Learner's working nuisance regressions. Subtracting $\log w$ from
each fitted logit before applying sigmoid gives the probability scale at
the population optimum of weighted BCE.
[Response training](https://github.com/henriarnoUG/rank-learner/blob/0ef9b6d3bac6678a020ea13897648bd74430d5ac/experiments/criteo/nuisances.ipynb#L192-L261) ·
[T-learner evaluation](https://github.com/henriarnoUG/rank-learner/blob/0ef9b6d3bac6678a020ea13897648bd74430d5ac/experiments/criteo/evaluation.ipynb#L199-L225)

## Reproduce the Lean checks

The root package builds the exact finite examples with `lake build` and
reports their dependencies in `OpenCausalScience/Axioms.lean`. The real
derivative and minimizer proofs use the pinned Mathlib in `analysis`.
From that directory run
`lake build OpenCausalScienceAnalysis.Estimation.RankLearner`. The analysis
axiom commands are listed in `FocusedAxioms.lean`.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | ICML 2026 and rank-learner 0ef9b6d | Source comparison of Theorems 5.1–5.2 and data_utils.py | `gpt-6.3-astra` | `persistent` | The population result uses the raw pseudo-label. The implementation clamps the orthogonal target to the unit interval. |
