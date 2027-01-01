# Ham et al. (2026), query misspecification in causal foundation models

<!-- topic: Causal machine learning -->

[Paper index](../paper-checks.md)

Junha Ham, Deokgyu Kim, Doeun Kim, Serjin Kim and Sanghack Lee,
*A Structural View of Query Misspecification in Causal Foundation Models*,
SPIGM workshop at ICML 2026. The OpenReview PDF has SHA-256
`5c75aafb855f8e4bc025d2bce7c0b7b9e071eb288c75ea00ce230a2ba96b7696`.
[OpenReview record](https://openreview.net/forum?id=HZ2mgJ8OJs) ·
[PDF](https://openreview.net/pdf?id=HZ2mgJ8OJs) ·
[FMSD companion](ham-et-al-2026-cfm-post-treatment.md)

## Proposition 5.1 and Appendix B.1

[`CFMPostTreatment`](../../analysis/OpenCausalScienceAnalysis/Papers/HamEtAl2026CFMWorkshops/CFMPostTreatment.lean)
proves the bias decomposition using the natural indirect effect, the
interaction term and the arm-differenced selection term.
`PotentialOutcomes.bias_decomposition` uses finite conditional means at a
query value supported by both arms. `PotentialOutcomes.bias_decomposition_integral`
uses integrable potential outcomes and supplied arm-specific
conditional-mean values. `AdditiveMediator.mediator_pehe_limit` and
`AffineCollider.collider_pehe_limit` cover the limits in Propositions B.2
and B.4 on finite query distributions, assuming pointwise convergence to
the target contrast. The collider limit also assumes the Gaussian
conditional-mean formula.

## Propositions 6.1–6.3 and Lemma A.7

In [`CFMQueryMisspecification`](../../analysis/OpenCausalScienceAnalysis/Papers/HamEtAl2026CFMWorkshops/CFMQueryMisspecification.lean),
`proposition_6_1_kl_ae` proves strictly positive KL almost everywhere on
the measurable subset where the recovered conditioned and marginal laws
differ. The real-valued log-score theorem `strategy_log_likelihood_gap`
assumes a common reference measure, absolute continuity of the true law
with respect to both predictions, and log densities integrable under the
true law. The score for the omitted-variable query is higher exactly when
its KL is smaller. `eventually_omitted_query_log_likelihood_gt` gives the
eventual comparison at a fixed query as the omitted-variable KL goes to
zero.

`mediator_scm_kl` and `collider_scm_kl` derive the marginal and conditional
Gaussian laws from independent noises. With positive noise variances and
the corresponding nonzero coefficient, they establish the paper's exact
finite positive KL formulas almost everywhere under the conditioning law.

## Sections 3–4, the training query surface

[`CFMTrainingSurface`](../../analysis/OpenCausalScienceAnalysis/Papers/HamEtAl2026CFMWorkshops/CFMTrainingSurface.lean)
proves in `trainingKL_lintegral_eq_zero_iff` that zero expected KL yields
recovery almost everywhere under the training-query measure, given
measurability of the KL integrand almost everywhere. The finite theorem
`exists_zero_loss_with_off_surface_prediction` gives an unrestricted
predictor with zero training loss and any prescribed positive law at a
zero-weight query.

`same_observations_can_require_distinct_intervention_predictions` gives two
finite causal models with identical observational records and different
intervention laws. A common prediction has positive average KL on the two
targets.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | OpenReview HZ2mgJ8OJs | Source comparison of Proposition 5.1, §6 and Appendix B | `gpt-6.3-astra` | `persistent` | The contrast decomposition and the query assumptions concern the stated structural model. The training setup is separate. |
