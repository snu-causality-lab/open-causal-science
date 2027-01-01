# Pearl and Bareinboim (2014), external validity

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

*External Validity: From Do-Calculus to Transportability Across Populations*,
*Statistical Science* 29(4), pp. 579–595. Theorem 2 gives stratum-specific
invariance when $Y\perp S\mid X,Z$ in $D_{\bar X}$. For observed
pretreatment $Z$, Corollary 1 gives Eq. (3.1),
$P_t(y\mid do(x))=\sum_z P_s(y\mid do(x),z) P_t(z)$.
[Eq. (3.1)](https://ftp.cs.ucla.edu/pub/stat_ser/r400-reprint.pdf#page=7) ·
[Figure 4(a)](https://ftp.cs.ucla.edu/pub/stat_ser/r400-reprint.pdf#page=9) ·
[Theorem 2 and Corollary 1](https://ftp.cs.ucla.edu/pub/stat_ser/r400-reprint.pdf#page=11)

## Theorem 2 and Corollary 1 for finite kernels

[Transport.lean](../../OpenCausalScience/Papers/PearlBareinboim2014/Transport.lean)
uses normalized finite kernels on a common DAG with explicit latent
vertices. Source and target are values of $S$. Each supported stratum
corresponds to an assignment of the conditioning variables, including
any fixed treatment coordinates in the query. `KernelQuery.stratum_transport`
derives stratum invariance from separation via
[Rule 1](../../OpenCausalScience/Papers/Pearl1995/RuleOneKernels.lean)
where both domains have support.

`KernelQuery.atomic_transport_outcome` applies Theorem 2 after replacing
the $X$ kernels with point masses and cutting incoming arrows. The
domain and covariate readouts use an ancestral set untouched by the
intervention, so the target weights can be computed from the
observational law. The finite sum uses
`BoekenEtAl2024.DomainPivot.transported_mean_eq`, with duplicate-free
outcome and stratum lists and source experimental support in each
positive-weight target stratum.

## S-admissibility in Figure 4(a)

[Figure4A.lean](../../OpenCausalScience/Papers/PearlBareinboim2014/Figure4A.lean)
preserves the directed edges $S\to Z$, $Z\to X$, $Z\to Y$, and $X\to Y$,
and both bidirected edges $X\leftrightarrow Z$ and $X\leftrightarrow Y$.
After cutting the three edges with arrowheads into $X$,
`no_active_path_with_z` proves separation of $Y$ and $S$ given $X,Z$ and
`active_path_without_z` proves connection given $X$ alone.

## Finite factorization and source support

In the finite Figure 4(a) model, the independent latent roots $U,W$ are
common causes of $X,Y$ and $X,Z$ respectively. Only the $Z$ kernel varies
by domain. `arm_joint_factor` factors the postintervention cell into the
domain's $Z$ marginal and a shared response obtained by summing out $U$.
On supported strata, `arm_stratum_invariance` cancels the marginal and
`arm_transport` gives Eq. (3.1) with an outcome indicator as payoff.
[Finite weighting theorem](../../OpenCausalScience/Papers/BoekenEtAl2024/DomainPivot.lean)

The supported binary fixture gives source responses $(5/12,3/4)$ under
$do(X=1)$ and target weights $(1/4,3/4)$. The resulting target risk is $2/3$.
`observed_target_weight` recovers these weights from the observed target law.

With the same graph and target weights but no source $Z=1$ units,
`missing_source_support` checks that weighting returns no value. The two
models agree on both observed laws and both source $X$-arm tables.
`witness_target_differs` gives target risks $2/3$ and $5/12$ under
$do(X=1)$. Source trials setting both $X$ and $Z$ can distinguish the models.

[Lean replay and JSON fixture](../cga.md#compare-dynamic-policies-and-transport)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | Statistical Science 29 (2014), UCLA R-400 reprint | Source comparison of Eq. (3.1), Figure 4(a), Theorem 2 and Corollary 1 | `gpt-6.3-astra` | `persistent` | The transport formula weights source conditional effects by the target distribution of the observed pretreatment covariates. |
