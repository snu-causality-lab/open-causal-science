# Mooij, Magliacane and Claassen (2020), Joint Causal Inference

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

## Figure 12

Proposition 16 starts from three observational independence and dependence statements, background knowledge that `X₂` does not cause `X₁`, faithfulness of the simple SCM, and absence of selection bias. The first three conclusions state that `X₂ → X₃` is present, there is no reverse ancestry, and there is no bidirected `X₂ ↔ X₃`. [JMLR, Proposition 16 and Figure 12](https://jmlr.org/papers/volume21/17-123/17-123.pdf#page=35)

`lcd_figure12` assumes the corresponding σ-connected and σ-separated queries in a three-vertex directed mixed graph, and rules out all but the three edge patterns in Figure 12 without assuming acyclicity. The remaining choice is `X₁ → X₂`, `X₁ ↔ X₂`, or both. `LCDGraph.lcd_conclusions` derives conclusions (i)–(iii). The conversion from statistical independence and dependence to the graphical queries uses the paper's Markov and faithfulness results and the walk convention from the [shared σ-separation companion](mooij-claassen-2020-cyclic-fci.md). [Definition 7 and Theorem 8](https://jmlr.org/papers/volume21/17-123/17-123.pdf#page=10) [JointCausalInference.lean](../../OpenCausalScience/Papers/MooijEtAl2020/JointCausalInference.lean)

## Equation (6)

`LCDFiniteSCM.intervention_eq_observational_conditional` proves `P(X₃ = y | do(X₂ = x)) = P(X₃ = y | X₂ = x)` at supported treatment values in a finite rational SCM representation. The upstream noise can include a shared cause of `X₁` and `X₂`. The outcome depends only on `X₂` and its own noise, independent of the upstream noise. The representation is a premise of this probability proof. For the probability interpretation, the noise weights are nonnegative and sum to one on each enumerated state space. [JMLR, Eq. (6)](https://jmlr.org/papers/volume21/17-123/17-123.pdf#page=36) [JointCausalInference.lean](../../OpenCausalScience/Papers/MooijEtAl2020/JointCausalInference.lean)
