# Ham et al. (2026), post-treatment variables in causal foundation models

<!-- topic: Causal machine learning -->

[Paper index](../paper-checks.md)

Junha Ham, Deokgyu Kim, Doeun Kim, Serjin Kim and Sanghack Lee,
*Causal Foundation Models Perform Better without Post-treatment Variables*,
FMSD workshop at ICML 2026. The OpenReview PDF has SHA-256
`1d431a3b3fee3624fc2a9911c97620318bcd528fcc33a675086c57dac04d58c5`.
[OpenReview record](https://openreview.net/forum?id=ULoLF1aOo1) ·
[PDF](https://openreview.net/pdf?id=ULoLF1aOo1) ·
[SPIGM companion](ham-et-al-2026-cfm-query-misspecification.md)

## Proposition 3.1 and Appendix C.2

[`CFMPostTreatment`](../../analysis/OpenCausalScienceAnalysis/Papers/HamEtAl2026CFMWorkshops/CFMPostTreatment.lean)
treats a fixed pre-treatment stratum. `PotentialOutcomes.bias_decomposition`
proves Equation (2) for finite populations. The bias of the fixed-value
query is the negative natural indirect effect, minus the interaction term,
plus the difference of the two arm-specific selection terms. Both arms must
assign positive mass to the query value for the finite conditional means
to have their probability interpretation.
`PotentialOutcomes.bias_decomposition_integral` proves the identity for
integrable potential outcomes given the two arm-specific conditional-mean
values at the query.

## Corollaries C.3–C.4 and Propositions C.5–C.6

`AdditiveMediator.mediator_corollary` gives bias $-\beta\delta$ in the
finite additive model with independent disturbances.
`AffineCollider.collider_corollary` gives $-\rho(\delta+\beta\alpha)$ when
the two conditional means satisfy the Gaussian regression formula.
`AdditiveMediator.mediator_pehe_limit` and `AffineCollider.collider_pehe_limit`
derive the PEHE limits on finite query populations under pointwise
convergence to the corresponding fixed-value query contrast.

## Proposition C.14 and Propositions C.17–C.18

[`CFMQueryMisspecification`](../../analysis/OpenCausalScienceAnalysis/Papers/HamEtAl2026CFMWorkshops/CFMQueryMisspecification.lean)
proves strict KL divergence where the recovered conditioned law differs from
the marginal law. `strategy_log_likelihood_gap` derives the log-score gap
from the two KL divergences. The real-valued comparison assumes a common
reference measure, absolute continuity of the true law with respect to
both predictions, and log densities integrable under the true law.
`mediator_scm_kl` and `collider_scm_kl` derive the Gaussian formulas from
independent noises with positive variances and the nonzero coefficient in
the paper. The statements hold almost everywhere under the law of the
conditioning variable.

## Section 2, the training objective

[`CFMTrainingSurface`](../../analysis/OpenCausalScienceAnalysis/Papers/HamEtAl2026CFMWorkshops/CFMTrainingSurface.lean)
shows in `trainingKL_lintegral_eq_zero_iff` that zero expected KL is equivalent
to recovery almost everywhere under the training-query measure, assuming
the KL integrand is measurable almost everywhere. The PEHE limits use
convergence of the query contrast as a separate hypothesis.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | OpenReview ULoLF1aOo1 | Source comparison of Proposition 3.1 and Appendix C | `gpt-6.3-astra` | `persistent` | The structural bias decomposition is a population statement. The finite examples do not evaluate trained foundation models. |
