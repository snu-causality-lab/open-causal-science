# Chen and Darwiche (2026), state-specific identifiability

<!-- topic: Identification -->

[Paper index](../paper-checks.md) · [UAI 2026, On the Granularity of Causal Effect Identifiability](https://proceedings.mlr.press/v337/chen26c.html)

## A state-specific effect under context-specific independence

Proposition 6 separates identification of one intervention and outcome state from identification of the whole interventional distribution. Figure 1(a) has two independent latent roots, age and degree, and observed years `Y`, job `J`, and salary `S`. At the entry-level job state, the salary mechanism is independent of degree given years. The paper assumes strict positivity of the observed law. [Figure 1(a), p. 1184](https://raw.githubusercontent.com/mlresearch/v337/main/assets/chen26c/chen26c.pdf#page=4) · [Proposition 6 and its proof, p. 1195](https://raw.githubusercontent.com/mlresearch/v337/main/assets/chen26c/chen26c.pdf#page=15)

[StateSpecificIdentification.lean](../../OpenCausalScience/Papers/ChenDarwiche2026/StateSpecificIdentification.lean) uses the finite rational model in Appendix D.2. Given normalized nonnegative conditional probability tables, the stated context-specific equality, and a supported denominator, `Model.state_recovery` derives the joint job–salary cell under an intervention on years.

`P(J = 0, S = s | do(Y = y)) = P(J = 0) P(S = s | Y = y, J = 0)`.

`Model.entry_level_identifiable` then proves equality of that cell across compatible parameterizations with the same positive observed law.

The two published parameterizations satisfy the same context-specific constraint and give exactly the same twelve strictly positive observed cells. Their `P(J = 1, S = 1 | do(Y = 0))` cells equal `99/400` and `99/20000`. The latent conditional tables may contain zero cells under the paper's positivity condition. `state_identifiable_variable_not_identifiable` combines these two results. The positive direction follows directly from the Figure 1(a) factorization and truncation. Algorithm 1 and the other separation propositions remain open here.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | UAI 2026, PMLR 337 | Source comparison of Figure 1(a), Proposition 6 and Appendix D.2 | `gpt-6.3-astra` | `persistent` | The example separates one state-specific effect from identification for all states. The entry-level context and positivity restriction matter. |
