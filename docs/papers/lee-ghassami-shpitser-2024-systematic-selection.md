# Lee, Ghassami and Shpitser (2024), data fusion under systematic selection

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

> **Verified counterexample** · [Theorem 2, parent overlap](#marginal-selector-support-and-parent-overlap) · Positive marginal support of a laidback selector setting can leave an outcome mechanism unobserved at a needed parent value.

The paper models the selection variable $S$ as part of the system. It
calls a setting *laidback* for $V$ if it leaves $V$'s original mechanism
in place. The target sets the selector to its all-laidback configuration
and applies the requested treatment. In a fully observed context-selected
SCM, Eq. (2) factors the target over its random ancestors. A factor for
$V$ uses the observations on the event that $V$'s mechanism is laidback.

[UAI 2024 proceedings, Definitions 1–2 and §5.2](https://proceedings.mlr.press/v244/lee24b.html)

## Marginal selector support and parent overlap

Take the fully observed DAG $W\to S$, $W\to Y$, $S\to Y$ with $W$ fair.
When $W=0$, the selector leaves $Y$ laidback. When $W=1$, the selector
fixes $Y$ to a value drawn by an independent fair bit. The original
mechanism assigns probability $1/2$ to $Y=1$ at $W=0$. At $W=1$, let
that probability be $1/4$ in the first model and $3/4$ in the second.
An independent uniform noise on four values realizes both original
mechanisms.

Both models have the same joint law of $(W,S,Y)$. The laidback setting
has probability $1/2$, so it meets the stated marginal context condition
for $Y$. Its joint probability with $W=1$ is zero. The factor
$P(Y\mid W=1,S^e_Y=0)$ in Eq. (2) is therefore unavailable. Setting
$S$ to the all-laidback configuration yields $P(Y=1)$ equal to $3/8$
and $5/8$, respectively. Setting $W=1$ as well yields $1/4$ and $3/4$.

[ContextSelectedGFormula.lean](../../OpenCausalScience/Papers/LeeGhassamiShpitser2024/ContextSelectedGFormula.lean)
checks normalized nonnegative kernels, equality of all observed cells,
and both pairs of target values. The declarations are
`witness_kernels_normalized`, `witness_kernels_nonnegative`,
`marginal_support_without_parent_overlap`, and
`nonidentification_without_parent_overlap`.

## Finite kernel substitution

`has_laidback_coverage_iff` checks the stated marginal condition on the
supplied ancestors and supported selector settings.
`has_parent_support_iff` checks positive denominators for the required
parent assignments. Given them and the factorization of each observed
laidback joint cell into the original kernel times its parent mass,
`recover_g_formula` proves Eq. (2)'s finite sum-of-products substitution.
The factorization is an explicit hypothesis. Deriving it from the
CS-SCM and proving the hidden-variable SS-ID branches are further proof
obligations.

[Proceedings PDF, Eq. (2) and Appendix A](https://raw.githubusercontent.com/mlresearch/v244/main/assets/lee24b/lee24b.pdf)

## Review history

Reviewed proceedings or journal PDF SHA-256 `128bc40220a61e06bf3bc12bdbd1fd664eaa11d8a00eff0a2e50261a025eff45`.

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-18 | [UAI 2024 proceedings](https://proceedings.mlr.press/v244/lee24b.html) | Definitions 1–2, Theorem 2 and Appendix A. Checked the parent-overlap counterexample and finite substitution. | `gpt-6.2-sol` | `ultra` | [Parent-overlap counterexample](#marginal-selector-support-and-parent-overlap) |
| 2027-01-01 | UAI 2024, PMLR 244 | Source comparison of Theorem 2 and §5.2 | `gpt-6.3-astra` | `persistent` | A marginal selector probability differs from conditional support at each required parent configuration. The example tests that distinction. |
