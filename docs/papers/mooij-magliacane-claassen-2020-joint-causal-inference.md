# Mooij, Magliacane and Claassen (2020), Joint Causal Inference

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

## Figure 12

Proposition 16 starts from three observational independence and dependence statements, background knowledge that `X₂` does not cause `X₁`, faithfulness of the simple SCM, and absence of selection bias. The first three conclusions state that `X₂ → X₃` is present, there is no reverse ancestry, and there is no bidirected `X₂ ↔ X₃`. [JMLR, Proposition 16 and Figure 12](https://jmlr.org/papers/volume21/17-123/17-123.pdf#page=35)

`lcd_figure12` assumes the corresponding σ-connected and σ-separated queries in a three-vertex directed mixed graph, and rules out all but the three edge patterns in Figure 12 without assuming acyclicity. The remaining choice is `X₁ → X₂`, `X₁ ↔ X₂`, or both. `LCDGraph.lcd_conclusions` derives conclusions (i)–(iii). The conversion from statistical independence and dependence to the graphical queries uses the paper's Markov and faithfulness results and the walk convention from the [shared σ-separation companion](mooij-claassen-2020-cyclic-fci.md). [Definition 7 and Theorem 8](https://jmlr.org/papers/volume21/17-123/17-123.pdf#page=10) [JointCausalInference.lean](../../OpenCausalScience/Papers/MooijEtAl2020/JointCausalInference.lean)

## Equation (6)

`LCDFiniteSCM.intervention_eq_observational_conditional` proves `P(X₃ = y | do(X₂ = x)) = P(X₃ = y | X₂ = x)` at supported treatment values in a finite rational SCM representation. The upstream noise can include a shared cause of `X₁` and `X₂`. The outcome depends only on `X₂` and its own noise, independent of the upstream noise. The representation is a premise of this probability proof. For the probability interpretation, the noise weights are nonnegative and sum to one on each enumerated state space. [JMLR, Eq. (6)](https://jmlr.org/papers/volume21/17-123/17-123.pdf#page=36) [JointCausalInference.lean](../../OpenCausalScience/Papers/MooijEtAl2020/JointCausalInference.lean)

## Direct intervention targets

[DirectTargets.lean](../../OpenCausalScience/Papers/MooijEtAl2020/DirectTargets.lean)
formalizes the two graph readouts of Proposition 42. If a structural
context arrow must project to an adjacency in the supplied DPAG,
nonadjacency rules out a direct target. For a positive readout, a context
arrow in the DPAG transfers to the DMAG. If it were indirect, the
inducing-walk premise from Lemma 41 supplies a system intermediary and
a walk into it. Visibility of its arrow to the outcome contradicts that
walk by Zhang's visibility result.

The Lean theorem exposes the FCI-JCI123 representation and visibility
transfer as premises. The construction of those premises from a faithful
SCM and the indirect-witness step from Lemma 41 are separate obligations.
In Figure 44, the proof constructs the inducing walk $C\to X_1\leftrightarrow X_2$
using $X_1\to X_2$ for the interior collider's ancestry. It checks the
absence of a structural $C\to X_2$ arrow and the failed visibility test at
$X_1$ in the graph obtained by replacing $X_1\mathrel{\circ{-}\circ}X_2$
with $X_1\to X_2$. This is the kind of case left unresolved by
CGA's `jci123_direct_targets`.
[Figure 44 and Proposition 42](https://www.jmlr.org/papers/volume21/17-123/17-123.pdf#page=98)

## Review history

| Reviewed (YYYY-MM-DD) | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-31 | JMLR 2020, Appendix B.5 | Conditional Proposition 42 implications and Figure 44 | not recorded | not recorded | `DirectTargets.lean` |
