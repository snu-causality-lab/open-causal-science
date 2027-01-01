# Mooij, Magliacane and Claassen (2020), Joint Causal Inference

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

## Figure 12

Proposition 16 assumes a faithful simple SCM on three observed variables,
no selection bias, and background knowledge excluding directed ancestry
from `X₂` to `X₁`. The observational distribution has marginal dependence
between `X₁` and `X₂` and between `X₂` and `X₃`, and conditional independence
of `X₁` and `X₃` given `X₂`. The three possible graphs all have
`X₂ → X₃` and exclude reverse ancestry and `X₂ ↔ X₃`. [JMLR, Proposition 16 and Figure 12](https://jmlr.org/papers/volume21/17-123/17-123.pdf#page=35)

`lcd_figure12` assumes the corresponding σ-connected and σ-separated queries in a three-vertex directed mixed graph, and derives the three possible edge patterns in Figure 12 while allowing directed cycles. The remaining choice is `X₁ → X₂`, `X₁ ↔ X₂`, or both. `LCDGraph.lcd_conclusions` derives conclusions (i)–(iii). The conversion from statistical independence and dependence to the graphical queries uses the paper's Markov and faithfulness results and the walk convention from the [shared σ-separation companion](mooij-claassen-2020-cyclic-fci.md). [Definition 7 and Theorem 8](https://jmlr.org/papers/volume21/17-123/17-123.pdf#page=10) [JointCausalInference.lean](../../OpenCausalScience/Papers/MooijEtAl2020/JointCausalInference.lean)

## Equation (6)

`LCDFiniteSCM.intervention_eq_observational_conditional` proves `P(X₃ = y | do(X₂ = x)) = P(X₃ = y | X₂ = x)` at supported treatment values in a finite rational SCM representation. The upstream noise can include a shared cause of `X₁` and `X₂`. The outcome depends only on `X₂` and its own noise, independent of the upstream noise. The representation is a premise of this probability proof. For the probability interpretation, the noise weights are nonnegative and sum to one on each enumerated state space. [JMLR, Eq. (6)](https://jmlr.org/papers/volume21/17-123/17-123.pdf#page=36) [JointCausalInference.lean](../../OpenCausalScience/Papers/MooijEtAl2020/JointCausalInference.lean)

## Direct intervention targets

Proposition 42 assumes a faithful, acyclic joint SCM for context and
system variables. Joint Causal Inference (JCI) Assumptions 0–3 specify a
simple joint SCM, absence of system-to-context arrows and context–system
confounding, and a bidirected clique among the context vertices. Supply
the DPAG returned by FCI-JCI123 with the exact oracle for that joint law.
A system vertex `i` nonadjacent to a context `k` is a definite nontarget.
To confirm a direct target, require `k → i` and inspect each
system vertex `j` with `k → j` and one of `j o-o i`, `j o-> i`, or
`j -> i`. Starting from the original DPAG for each `j`, replace that edge
by `j → i` and check that this arrow is definitely visible. The test
passes if there are no such intermediaries. [JCI §3.4 and Proposition 42, p. 99](https://www.jmlr.org/papers/volume21/17-123/17-123.pdf#page=99)

[DirectTargets.lean](../../OpenCausalScience/Papers/MooijEtAl2020/DirectTargets.lean)
proves both readouts from explicit DPAG representation, visibility
transfer, and inducing-walk premises. For the positive readout, an
indirect context arrow would supply a system intermediary with an
inducing walk into it. Visibility contradicts that walk by Zhang's
result. Deriving the representation from an SCM and the witness
from Lemma 41 are separate obligations.

Figure 44 has structural edges `C → X1`, `X1 → X2`, and `X1 ↔ X2`.
The inducing walk `C → X1 ↔ X2` uses `X1 → X2` for the interior
collider's ancestry. The DPAG has `C → X1`, `C → X2`, and
`X1 o-o X2`. Lean checks that `C → X2` is indirect and that the
visibility test through `X1` fails. [Figure 44, p. 98](https://www.jmlr.org/papers/volume21/17-123/17-123.pdf#page=98)

CGA's `jci123_direct_targets(graph, context="C")` returns one row for
`C`. Its Figure 44 regression adds an isolated control `D` and
checks `confirmed_targets == ()`, `confirmed_non_targets == ("D",)`,
and `unresolved == ("X1", "X2")`. The caller supplies the FCI-JCI123
DPAG and its causal premises. Run the Lean check from the OCS checkout
and the regressions from the CGA checkout.

```sh
lake build +OpenCausalScience.Papers.MooijEtAl2020.JointCausalInference \
  +OpenCausalScience.Papers.MooijEtAl2020.DirectTargets
```

```sh
python -m pytest tests/python/test_joint_causal_inference.py
```

## Review history

| Reviewed (YYYY-MM-DD) | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-31 | JMLR 2020, Appendix B.5 | Proposition 42 readouts under representation premises and Figure 44 | not recorded | not recorded | [Direct intervention targets](#direct-intervention-targets) |
| 2027-01-01 | JMLR 21 (2020), 17-123 | Source comparison of Propositions 16 and 42, Figures 12 and 44 | `gpt-6.3-astra` | `persistent` | The ancestry restriction belongs to Proposition 16. Figure 44 gives a partial target classification. The extra control is a CGA addition. |
