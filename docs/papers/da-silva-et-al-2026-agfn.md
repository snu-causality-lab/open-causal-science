# da Silva et al. (2026), expert feedback for ancestral graphs

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)

*Expert-aided causal discovery of ancestral graphs*, Information Sciences
756, 123816. [Version of record](https://doi.org/10.1016/j.ins.2026.123816) ·
[Aalto University record](https://aaltodoc.aalto.fi/handle/123456789/146332) ·
[Journal PDF](https://aaltodoc.aalto.fi/server/api/core/bitstreams/53bb2a2b-053e-4f2c-90c8-7bcd5d442049/content)

## Fixed-confidence posterior

Equation (4) models reports about the four edge labels
`none, forward, reverse, bidirected` for a variable pair with a fixed
order for interpreting arrows. At accuracy $\pi\in[0,1]$, the correct
label receives probability $\pi$ and each other label receives
$(1-\pi)/3$. The product likelihood of Lemma 4.1 uses conditionally
independent reports with common accuracy. Its exponents count reports
matching the proposed label and the remaining reports. Appendix A.3
multiplies this likelihood by the label prior.

[ExpertFeedback.lean](../../OpenCausalScience/Papers/DaSilvaEtAl2026/ExpertFeedback.lean)
proves the response-row normalization, the product-to-count identity and
the posterior normalization given positive evidence mass. It checks
conflicting reports and nonuniform prior weights with exact rational
arithmetic. The authors' `get_posterior` uses a uniform label prior and
computes the same fixed-confidence update in log space for interior
accuracies. [Author implementation](https://github.com/ML-FGV/agfn/blob/83427907ad345150ea73cf36217ccc15e6263cf7/src/agfx/eitl.py#L98-L115)

The displayed Beta-confidence posterior in Lemma 4.1 omits the label
prior that appears in Appendix A.3. A uniform label prior makes that
factor constant across labels. A nonuniform prior retains it in the
posterior weights. The Lean checks concern the fixed-confidence model in
Equation (4). [Lemma 4.1, p. 10](https://aaltodoc.aalto.fi/server/api/core/bitstreams/53bb2a2b-053e-4f2c-90c8-7bcd5d442049/content#page=11) ·
[Appendix A.3, p. 18](https://aaltodoc.aalto.fi/server/api/core/bitstreams/53bb2a2b-053e-4f2c-90c8-7bcd5d442049/content#page=19)

For the rate printed in Appendix A.4, take fixed $\alpha,\beta>0$
and $p_N=n/N$ bounded away from zero and one. Stirling's formula applied
to the two numerator Gamma terms and the denominator gives
$\log B(n+\alpha,N-n+\beta)
= N[p_N\log p_N+(1-p_N)\log(1-p_N)]+O(\log N)$.
The $N\log N$ terms cancel. With fixed positive label priors and
interior limiting report frequencies $p_*,p$, the Beta posterior
log-odds divided by $N$ converge to $f(p_*)-f(p)$ for
$f(t)=t\log 3+t\log t+(1-t)\log(1-t)$. The same log-odds divided by
$N\log N$ tend to zero. This calculation concerns the displayed
Beta-model rate. The asymptotics are outside the Lean and CGA checks.
[Appendix A.4, pp. 19–20](https://aaltodoc.aalto.fi/server/api/core/bitstreams/53bb2a2b-053e-4f2c-90c8-7bcd5d442049/content#page=20)

Definition 4.1 log-pools the policy probabilities conditional on the
chosen pair with that pair's expert posterior. It uses powers $\beta_N$
and $1-\beta_N$ and normalizes over the available labels. CGA implements
the local pooling step for supplied probabilities and a supplied weight.
[Journal PDF, Definition 4.1](https://aaltodoc.aalto.fi/server/api/core/bitstreams/53bb2a2b-053e-4f2c-90c8-7bcd5d442049/content#page=12)

## Active query inputs

Definition 4.2 and Algorithm 2 minimize the expected entropy of the
posterior *after* the next response. They weight each hypothetical
response under the specified prior. The authors' `next_query(ENTROPY)`
maximizes the current expert-posterior entropy. The `EDGES` mode
maximizes the entropy of empirical label frequencies from rollouts.
[Journal PDF, pp. 12–13](https://aaltodoc.aalto.fi/server/api/core/bitstreams/53bb2a2b-053e-4f2c-90c8-7bcd5d442049/content#page=13) ·
[Author query implementation](https://github.com/ML-FGV/agfn/blob/83427907ad345150ea73cf36217ccc15e6263cf7/src/agfx/eitl.py#L139-L166)

Lean proves that prior-predictive response weights sum to one for a
normalized prior. The [exact replay](../../replay/ExpertFeedback.lean)
and [JSON fixture](../../replay/fixtures/expert-feedback.json) give the
response weights and updated posterior rows for a pair with a two-label
prior and one previous report. Those rows are the inputs to the entropy
calculation. The score uses real logarithms. The GFlowNet training,
policy refinement and asymptotic consistency are outside this
formalization.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | Information Sciences 756, 123816 | Source comparison of Eq. (4), Lemma 4.1 and Appendix A.3 | `gpt-6.3-astra` | `persistent` | The four-class likelihood distributes error over three wrong labels and uses conditional independence for repeated reports. |
