# Karlsson et al. (2026), the QR-learner

<!-- topic: Treatment effect estimation -->

[Paper index](../paper-checks.md)

> **Verified counterexample** · [Lemma 1 with covariate-dependent assignment](#lemma-1-and-covariate-dependent-assignment) · A stratified randomized trial gives variance 3/4 for Lemma 1’s epsilon and a printed upper bound of 3/5.
> **Verified discrepancy** · [§4.2 and Appendix A.2](#pseudo-risk-decomposition) · The displayed cross term has the opposite sign.

The source is Rickard K. A. Karlsson, Piersilvio De Bartolomeis, Issa J.
Dahabreh, and Jesse H. Krijthe, *Robust Estimation of Heterogeneous Treatment
Effects in Randomized Trials Leveraging External Data*, AISTATS 2026, PMLR 300,
pp. 1783–1791. The proceedings PDF used for the checks has SHA-256
`8e30a7f3a74f6fd6ee3d7b9d09bd247b15290b994079ab6b6a48bde2e61ea344`.
[Proceedings and supplement](https://proceedings.mlr.press/v300/karlsson26a.html)

## Pseudo-risk decomposition

Write $f$ for a fixed CATE candidate and $\tau$ for the true CATE.
Trial membership is $S=1$. With known trial propensity
$e(X)=\Pr(A=1\mid X,S=1)$ and fixed nuisance functions $h_0,h_1$, Eq. (3) uses

$$
\psi=\frac{A-e(X)}{e(X)(1-e(X))}(Y-h_A(X))+h_1(X)-h_0(X).
$$

The squared loss expands to

$$
(\psi-f)^2=(\tau-f)^2+2(\tau-f)(\psi-\tau)+(\psi-\tau)^2.
$$

The cross term carries a plus sign when written in this order. For example,
$\psi=2$, $\tau=1$, and $f=0$ give a squared loss of 4 and a right-hand side
of 0 with the printed sign. Lean checks the identity for rational values in
`squared_loss_decomposition` and the example in `printed_cross_term_fails`.
For a common nuisance fit, the final term cancels when comparing two
candidates. The empirical loss itself varies with the candidate.

For Theorem 1, `assignment_mean_pseudo_outcome` averages Eq. (3) over Bernoulli
assignment with known probability $0<e(X)<1$, conditional on a unit's
potential outcomes and covariates. It returns $Y^1-Y^0$ for arbitrary fixed
nuisances. In a covariate stratum, averaging again gives $\tau$.
`stratum_pseudo_risk` and `population_pseudo_risk` show that the population
pseudo-risk equals the true squared CATE risk plus a term independent of $f$.
When the class contains $\tau$, minimizers agree with it on the support of
the trial covariates. The cross term has mean zero for a fixed candidate, so
the sign in the sample display leaves this population conclusion intact.
The Lean statements work with finite rational trial laws. [Lean proof](../../OpenCausalScience/Papers/KarlssonEtAl2026/PseudoRisk.lean)

For $e(X)\equiv 1/2$, `balanced_r_loss` checks the pointwise identity from
Appendix B's setting. With the R-learner outcome nuisance
$m=(h_1+h_0)/2$, the squared R-loss
$[Y-m-(A-1/2)f]^2$ equals one quarter of $(\psi-f)^2$. The identity uses
the same nuisance and candidate in both losses.
[Lean proof](../../OpenCausalScience/Papers/KarlssonEtAl2026/PseudoRisk.lean)

## Lemma 1 and covariate-dependent assignment

The printed Lemma 1 bounds the variance of
$\epsilon=(\tau(X)-f(X))(\psi-\tau(X))$ by
$\widetilde C\{2(L_1+L_0)+\widetilde\sigma^2\}$, where each $L_a=\mathbb E[w_a(X)(Y-h_a(X))^2\mid A=a,S=1]$,
$w_1=(1-e)/e$, $w_0=e/(1-e)$, and
$\widetilde C=\max_x(\tau(x)-f(x))^2$.

Conditions 1 and 2 permit $e(X)$ to vary by stratum and require consistency,
positive arm probabilities, and conditional exchangeability. In the following
two-stratum trial, both potential outcomes are zero. Use $h_0=0$, set $h_1=1$
in the rare stratum and zero elsewhere, and take $f=1$ everywhere.

| Stratum | Trial probability | Known treatment probability | $\psi$ if treated | $\psi$ if control |
| --- | ---: | ---: | ---: | ---: |
| Rare | $1/4$ | $1/4$ | $-3$ | $1$ |
| Common | $3/4$ | $3/4$ | $0$ | $0$ |

The assignment is randomized given the stratum and the nuisances are fixed.
Here $\tau=0$, $\widetilde C=1$, $\widetilde\sigma^2=0$, and
$\mathrm{Var}(\epsilon)=3/4$. The rare stratum has probability $1/10$
among treated units, giving $L_1=3/10$ and $L_0=0$. The printed bound is
$3/5<3/4$. `stratified_design` checks the trial probabilities and overlap.
`printed_bound_counterexample` checks the centered cross term, its variance,
and both arm risks. [Lean counterexample](../../OpenCausalScience/Papers/KarlssonEtAl2026/VarianceCounterexamples.lean)

The potential-outcome expression in Appendix A.3 averages over the trial
covariate distribution. The observed-data risks that preserve this average are

$$
L_a^{\mathrm{std}}=\mathbb E_{X\mid S=1}
\left[w_a(X)\,\mathbb E[(Y-h_a(X))^2\mid X,A=a,S=1]\right],
$$

Equivalently, these risks weight the arm indicator by
$w_a(X)/\Pr(A=a\mid X,S=1)$ inside the trial expectation.
Conditioning on an arm changes the distribution of $X$ when $e(X)$ varies.
For constant propensity, each standardized risk equals the printed risk.

`standardized_variance_bound` proves the bound with $L_a^{\mathrm{std}}$ for
finite randomized laws, using the potential-outcome residuals and
$\mathbb E[(Y^1-Y^0-\tau(X))^2\mid S=1]$ for
$\widetilde\sigma^2$. The latter equals
$\mathrm{Var}(Y^1-Y^0\mid S=1)-\mathrm{Var}(\tau(X)\mid S=1)$
when $\tau$ is the conditional mean effect. The proof uses the mean-zero
cross term and the two-arm conditional squared error.
[Lean proof](../../OpenCausalScience/Papers/KarlssonEtAl2026/PseudoRisk.lean)

## When lower variance lowers expected squared PEHE

For a fixed training design, suppose the true CATE is $\tau(x)=\beta x$ and
the fit uses candidates $f(x)=(\beta+\delta)x$ over unrestricted coefficients.
Put $A=\overline{x^2}>0$, $B=\overline{x(\psi-\tau)}$ and
$C=\overline{(\psi-\tau)^2}$. The empirical loss is
$C+A\delta^2-2B\delta$ and its unique minimizer is $\widehat\delta=B/A$.

With a fixed test covariate second moment $T$, the squared PEHE of that fit
is $T(B/A)^2$. If $\mathbb E[B\mid D]=0$ for the given training design $D$,
the conditional expected squared PEHE is
$(T/A^2)\mathrm{Var}(B\mid D)$. Decreasing the variance of
$B$ then decreases expected squared PEHE when $T>0$ and the variance decrease
is strict. For any fixed $\delta\ne 0$, the empirical cross term has variance
$4\delta^2\mathrm{Var}(B)$. The calculation compares actual variances
while holding the design, fitted class, and test law fixed. Comparing upper
bounds alone leaves either ordering of the actual variances possible.

Lean checks the quadratic expansion, unique minimizer, test-risk
factorization, cross-term variance, and the weak ordering of expected squared
PEHE under a variance ordering in `LinearPEHE`.
[Lean proof](../../OpenCausalScience/Papers/KarlssonEtAl2026/LinearPEHE.lean)

## Lower variance can worsen model selection

Use a single covariate stratum and a 1:1 randomized trial. Let $Y^0=Y^1=U$,
with $U=2/5$ with probability $1/5$ and $U=0$ otherwise. The true CATE is
zero. Use one trial observation for empirical risk minimization over the
constant candidates $\{0,1\}$. The candidate 1 wins precisely when
$\psi>1/2$. Both nuisance choices below use the same constant for each arm.

| Nuisance $h_0=h_1$ | Variance of $\epsilon$ for candidate 1 | Expected squared PEHE |
| --- | ---: | ---: |
| $1/5$ | $4/25$ | $0$ |
| $2/25$ | $64/625$ | $1/10$ |

With nuisance $1/5$, the score magnitude is always $2/5$. With nuisance
$2/25=\mathbb E[U]$, the score is $16/25$ for a treated unit with $U=2/5$,
which occurs with probability $1/10$. The empirical minimizer selects
candidate 1 on exactly this event, raising its selection probability
from zero to $1/10$ as the variance falls. The true squared PEHE is 0 for candidate 0 and 1 for candidate 1
under either nuisance choice. The cross term for candidate 0 is always zero.

`binary_erm_loss_le` checks the selection rule. `lower_variance_higher_expected_pehe`
checks both centered cross terms, the strict variance decrease, and the strict
increase in expected squared PEHE. This example tests the proposed implication
from variance to finite-sample accuracy. The paper discusses variance
reduction as a strategy in §4.2 and leaves the general accuracy question open
in §7. [Lean counterexample](../../OpenCausalScience/Papers/KarlssonEtAl2026/VarianceCounterexamples.lean)

## Reproduce the checks

The modules use the root Lean package and its pinned toolchain. `lake build`
includes all three modules. Run `lake env lean -DwarningAsError=true
OpenCausalScience/Axioms.lean` for the axiom reports.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | AISTATS 2026, PMLR 300 | Source comparison of Theorem 1, Lemma 1, §4.2 and Appendix A.2 | `gpt-6.3-astra` | `persistent` | The variance objection uses varying assignment probability. The cross term concerns a separate algebraic step, leaving the pseudo-risk identity distinct. |
