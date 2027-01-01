# Kim, Oh and Lee (2026), length bias in RLHF

<!-- topic: Causal machine learning -->

[Paper index](../paper-checks.md)

> **Verified discrepancy** · [Signed inequality in arXiv v1 Appendix E](#signed-inequality-in-appendix-e) · Under exact length invariance, imposing the inequality on both orders of a content pair forces their scores to agree.

The checks use the AAAI 2026 paper *Mitigating Length Bias in RLHF
through a Causal Lens* and the separately versioned appendix in
arXiv:2511.12573v1. The proceedings PDF has SHA-256
`f12dd2326decd23ea66d21184eea1015c2df1adbc1912153154dd3254117b2a6`
and the arXiv v1 PDF has SHA-256
`32266686d6f74f5d5de228a4ab184ee0ff11327b51f7a712f838c30e6466d4f8`.
[AAAI proceedings](https://doi.org/10.1609/aaai.v40i21.38806) ·
[arXiv v1](https://arxiv.org/abs/2511.12573v1) ·
[Lean module](../../analysis/OpenCausalScienceAnalysis/Papers/KimOhLee2026/RLHFLengthBias.lean)

## Length edits and preference flips

At a fixed prompt the model scores a response from its content and
length. An edit changes the length of one response while preserving
content exactly. For §4.2, `reversal_witnesses_score_change` proves
that reversing a strict baseline ranking witnesses a nonzero
controlled effect on the edited score.
`majority_flag_refutes_length_invariance` applies this logic to the
strict majority threshold. A counterexample with a length effect
of one and zero reversals clarifies the scope of the diagnostic.
The model treats exact content preservation as an assumption
about the edit. The paper assesses it with a classifier.
[arXiv v1 §4.2](https://arxiv.org/html/2511.12573v1#S4.SS2)

## Fixed-length supervision

For the matched-length pairs of §4.3, adding any function of length
to both response scores leaves each score difference unchanged.
`same_length_dataset_loss_unchanged` proves the corresponding
invariance for a loss on those differences, including the
Bradley–Terry logistic data loss. The statement concerns exact
length equality. The separate bin example gives different scores
to responses with the same content and the same length bin.
[arXiv v1 §4.3](https://arxiv.org/html/2511.12573v1#S4.SS3)

## Marginal and paired interventions

`matching_intervention_laws_allow_different_pair_laws` compares two
renderers that use a fair latent bit. Both give the same response
law at each length. Pairing each unit's two renders yields flip
rates of zero and one, respectively. This is a finite example of
the difference between single-regime laws and the joint
comparison discussed in Appendix D.
[arXiv v1 Appendix D](https://arxiv.org/html/2511.12573v1#A4)

## Signed inequality in Appendix E

Appendix E of the preprint compares sigmoids of signed length and
content gaps for distinct contents and lengths. At fixed prompt and
under exact content preservation, Lean checks its implication for
each such assignment. For a nontrivial length set,
`signed_bound_and_length_invariance_force_constant_content`
proves that exact length invariance reduces the left score gap to
zero. The two orientations then require both content differences
to be nonnegative, so both are zero at each length.
`content_bound_for_ordered_pairs` checks the one-orientation
version ordered by score. The statements concern the printed
inequality and the idealized score model. Classifier accuracy and
the behavior of trained reward models are empirical questions.
[arXiv v1 Appendix E](https://arxiv.org/html/2511.12573v1#A5)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | AAAI 2026 and arXiv 2511.12573v1 | Source comparison of §§4.2–4.3 and preprint Appendices D–E | `gpt-6.3-astra` | `persistent` | The signed comparison is in the preprint appendix. The algebraic objection uses both orderings and exact length invariance. |
