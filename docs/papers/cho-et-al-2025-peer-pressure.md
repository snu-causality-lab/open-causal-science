# Cho, Hwang and Lee (2025), PEER Pressure

<!-- topic: Causal machine learning -->

[Paper index](../paper-checks.md)

> **Verified discrepancy** · [Encoder inputs in Eq. (2) and §4.3](#encoder-inputs) · The original and augmented inputs exchange encoders, and the two assignments can induce different feature laws.
> **Verified counterexample** · [Barlow Twins and mutual-information ordering](#barlow-twins-and-mutual-information) · A decrease in the population decorrelation loss can accompany a decrease in Gaussian mutual information.

The source is the CVPR 2025 paper *PEER Pressure: Model-to-Model
Regularization for Single Source Domain Generalization* and its
supplement. The main PDF has SHA-256
`60a2d19d0f809a3ff4e660c5feb340e2e9b05f083cffa5010911a0011ec4b758`
and the earlier review recorded this SHA-256 for the supplement
`ed8b4508ef2d2a85d78e70dc68e38200663f8f59e6ec26292bb6dc38cc04575c`.
[Proceedings PDF](https://openaccess.thecvf.com/content/CVPR2025/papers/Cho_PEER_Pressure_Model-to-Model_Regularization_for_Single_Source_Domain_Generalization_CVPR_2025_paper.pdf) ·
[Supplement PDF](https://openaccess.thecvf.com/content/CVPR2025/supplemental/Cho_PEER_Pressure_Model-to-Model_CVPR_2025_supplemental.pdf) ·
[Lean module](../../analysis/OpenCausalScienceAnalysis/Papers/ChoEtAl2025/PEERPressure.lean)

## Encoder inputs

Equation (2) in §4.1 applies the frozen task encoder to the original
input and the proxy encoder to the augmented input. The expression in
§4.3 exchanges these assignments.
`swapping_encoder_inputs_can_change_the_joint_law` counts the outcomes
for a fair pair of input bits and the identity projection head. Equation
(2) gives independent fair features, while the assignment from §4.3
gives two copies of one fair feature.
[Eq. (2)](https://openaccess.thecvf.com/content/CVPR2025/papers/Cho_PEER_Pressure_Model-to-Model_Regularization_for_Single_Source_Domain_Generalization_CVPR_2025_paper.pdf#page=4) ·
[§4.3](https://openaccess.thecvf.com/content/CVPR2025/papers/Cho_PEER_Pressure_Model-to-Model_Regularization_for_Single_Source_Domain_Generalization_CVPR_2025_paper.pdf#page=5)

## Barlow Twins and mutual information

The model uses the population version of Supplement Eq. (6) for
independent standardized Gaussian coordinate pairs. The diagonal
cross-correlations specify the full objective because the off-diagonal
terms vanish. Lean compares that objective with the sum of the usual
bivariate Gaussian mutual-information formulas. At correlations
$(0.6,0.6)$ the decorrelation loss is lower than at $(0.9,0.1)$, and the
mutual information is also lower, as proved by
`better_barlow_can_lower_gaussian_mi`. The check concerns the
ordering of the population objectives. Bounds under other assumptions
and empirical test performance are separate questions.
[Supplement §B.2, Eq. (6)](https://openaccess.thecvf.com/content/CVPR2025/supplemental/Cho_PEER_Pressure_Model-to-Model_CVPR_2025_supplemental.pdf#page=3) ·
[Gaussian formula, MIT 6.441 §2.3](https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf#page=25)

## Finite-batch normalization and averaging

For $n$ candidates including the positive, `inBatch_normalization`
and `inBatch_uniform_score` give the difference of $\log n$ between
the log probability printed in Supplement Eq. (5) and its normalized
contrastive score. At fixed batch size this additive constant leaves
the objective ordering unchanged. `finite_InfoNCE_lower_bound`
proves the normalized bound for the finite model with a uniformly
chosen positive index and a strictly positive normalized prediction.

For Algorithm 1 and Eq. (4), `append_snapshotMean` verifies the
coordinatewise update for the snapshot trajectory, counting repeated
snapshots separately. `nonlinear_in_parameters_mean_can_lose_prediction`
shows that predictors can agree at both snapshots and differ at the
averaged parameters.
[Algorithm 1 and Eq. (4)](https://openaccess.thecvf.com/content/CVPR2025/papers/Cho_PEER_Pressure_Model-to-Model_Regularization_for_Single_Source_Domain_Generalization_CVPR_2025_paper.pdf#page=5) ·
[Supplement Eq. (5)](https://openaccess.thecvf.com/content/CVPR2025/supplemental/Cho_PEER_Pressure_Model-to-Model_CVPR_2025_supplemental.pdf#page=2)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | CVPR 2025 and supplement | Source comparison of Eq. (2), §4.3, Algorithm 1 and Supplement §B.2, Eqs. (5)–(6) | `gpt-6.3-astra` | `persistent` | The encoder assignments differ. Supplement Eq. (6) uses empirical cross-correlations. The Lean comparison concerns the population objective. The indexed text was available, but the supplement file hash could not be recomputed. |
