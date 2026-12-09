# Pearl and Bareinboim (2014), external validity

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

*External Validity: From Do-Calculus to Transportability Across Populations*
appeared in *Statistical Science* 29(4), pp. 579–595. Theorem 2 derives
equality of the interventional outcome distribution within strata when
$Y\perp S\mid X,Z$ in $D_{\bar X}$. Corollary 1 uses an observed pretreatment
$Z$ satisfying this criterion to transport the marginal outcome by
Eq. (3.1), $\sum_z P_s(y\mid do(x),z) P_t(z)$.
[Eq. (3.1)](https://ftp.cs.ucla.edu/pub/stat_ser/r400-reprint.pdf#page=7) ·
[Figure 4(a)](https://ftp.cs.ucla.edu/pub/stat_ser/r400-reprint.pdf#page=9) ·
[Theorem 2 and Corollary 1](https://ftp.cs.ucla.edu/pub/stat_ser/r400-reprint.pdf#page=11)

## Theorem 2 and Corollary 1 for finite kernels

[Transport.lean](../../OpenCausalScience/Papers/PearlBareinboim2014/Transport.lean)
uses a common normalized kernel model on an explicit DAG that can include
latent vertices. Its domain readout selects the source and target by their
values of $S$. Each supported covariate stratum is represented by an
assignment to the conditioning coordinates, including any treatment
coordinates in the query. `KernelQuery.stratum_transport` uses
[Rule 1](../../OpenCausalScience/Papers/Pearl1995/RuleOneKernels.lean)
to derive the equality of the source and target outcome distributions
within each stratum supported by both domains.

`KernelQuery.atomic_transport_outcome` constructs the postintervention
kernels by inserting point masses at $X$ and removing their incoming
arrows. It applies Theorem 2 with the separation premise on that graph. If the domain and
covariate readouts depend only on an ancestral set untouched by the
intervention, their joint and marginal masses are the same as before
intervention. The proof uses that identity to replace the target arm
weights by the target observational weights in Eq. (3.1). It uses
`BoekenEtAl2024.DomainPivot.transported_mean_eq` for the finite sum and
requires experimental source support at each target stratum of nonzero
mass. Outcome and stratum lists enumerate the finite values without
duplicates.

## S-admissibility in Figure 4(a)

[Figure4A.lean](../../OpenCausalScience/Papers/PearlBareinboim2014/Figure4A.lean)
represents $S\to Z$, $Z\to X$, $Z\to Y$, and $X\to Y$, with latent common causes
for $X,Z$ and $X,Y$. The mixed graph preserves both bows. The intervention
removes $Z\to X$ and the two bidirected edges incident to $X$.
`no_active_path_with_z` proves separation given $X,Z$ in the resulting graph.
`active_path_without_z` proves connection given $X$ alone.

## Finite factorization and source support

The finite Figure 4(a) model has independent latent roots $U,W$ associated
with $X,Y$ and $X,Z$, respectively. Only the $Z$ kernel changes between
domains. After intervention on $X$, `arm_joint_factor` separates the
interventional joint cell into the domain-specific $Z$ marginal and
the response obtained by summing out $U$ with the shared outcome kernel.
`arm_stratum_invariance` cancels the covariate marginal on strata supported
by both domains. `arm_transport` then applies
[`BoekenEtAl2024.DomainPivot.transported_mean_eq`](../../OpenCausalScience/Papers/BoekenEtAl2024/DomainPivot.lean)
using the target marginal as weights. Its source-support premise requires
a source experimental stratum wherever the target marginal is positive.
With an outcome indicator as payoff, this specializes to Eq. (3.1).

The supported binary fixture gives source responses $(5/12,3/4)$ under
$do(X=1)$ and target weights $(1/4,3/4)$. The resulting target risk is $2/3$.
`observed_target_weight` recovers these weights from the observed target law.

The unsupported binary fixture keeps the same graph and target weights
while the source has no $Z=1$ units. `missing_source_support` checks that
the weighting function returns no value. `witness_observed_eq` and
`witness_source_arms_eq` establish that two models agree on every
observational cell in both domains and on both source $X$-arm tables.
`witness_target_differs` gives their different target risks $2/3$ and
$5/12$ under $do(X=1)$. These inputs permit interventions on $X$ in the
source. Source interventions that set $Z$ as well can distinguish the models.

[Lean replay and JSON fixture](../cga.md#compare-dynamic-policies-and-transport)
