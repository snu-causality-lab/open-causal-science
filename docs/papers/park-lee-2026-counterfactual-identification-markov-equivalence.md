# Park and Lee (2026), counterfactual identification under Markov equivalence

<!-- topic: Counterfactual identification -->

[Paper index](../paper-checks.md)

Min Woo Park and Sanghack Lee study identification from a partial ancestral
graph (PAG) without selection variables and a strictly positive observational
distribution. The references use [arXiv:2612.36892v1](https://arxiv.org/abs/2612.36892v1),
submitted on 22 December 2026. [Versioned manuscript](https://arxiv.org/html/2612.36892v1)

The [Mathlib companion][root] uses finite recursive structural causal models
with independent finite exogenous roots. A root may be shared by several
mechanisms. Model pairs agree on their observational distributions and are
compatible with the same PAG. In the main identification theorems, the
quantification ranges over common finite domains with an injective
interpretation of the values named in the query. Nonidentification can use
enlarged finite alphabets that preserve those names.

## Unnested queries and counterfactual factors

| Preprint | Lean result |
| --- | --- |
| Lemmas 1–2 | `Mec.CtfMec.minimization` removes irrelevant hard interventions. `ancestral_closure` verifies the closure of the possible-ancestor construction, and `past` uses that closure to prove the equality of the two events in the possible ancestral set transformation (PAST). [Tools][tools] |
| Proposition 2 | `Mec.CtfMec.Merge.Past.merging_indices` and `merging_conflict` prove the sum over one value per free response group and the zero result when a group has incompatible specified values. `indexEquiv` gives the bijection between these indices and admissible group-constant assignments. [Merge indices][merge] |
| Lemma 4 | `Mec.CtfMec.cc_subset_pc` proves containment of the c-component in an induced causal diagram in the possible c-component of the induced PAG. [Districts][districts] |
| Theorem 1 and equations (11)–(15) | `CtfLean.Graphical.factor` proves the equivalence for a parent-fixed counterfactual factor with one retained response per variable. Identification is equivalent to retaining whole buckets, successful ordinary identification, and passing both assignment checks. `Mec.CtfMec.FactorId.Retained.marginal_formula` gives the prefix-ratio expression on positive cells. [Factor decision][results] · [Prefix formula][retained] |
| Appendix F, Lemma 23 | `Mec.CtfMec.FactorId.Assignment.lemma71` through `lemma76` establish the six bucket and visibility properties used in the factor proof. `Retained.retained_lemma73` proves part (3) using an order on the retained buckets. [Bucket and visibility proofs][assignment] · [Retained order][retained] |

The ordinary `Identify` step uses `CtfLean.Ordinary.semanticTests` for
possible-parent and possible-c-component queries. These exact graph predicates
are classical decisions. `CtfLean.Ordinary.kernel_of_execution` proves that
successful execution yields an observational evaluator for the entire ordinary
kernel. The factor theorem includes the whole-bucket necessity for its
one-response inputs. Proposition 3 also concerns multiplicity after the
printed preprocessing, which would require connecting that preprocessing to
this theorem. [Ordinary kernel][ordinary] ·
[Proposition 3 and Theorem 1](https://arxiv.org/html/2612.36892v1#Thmtheorem1)

`Mec.CtfMec.FactorId.fixP_comps` and `fixP_eq_Q` prove the parent-fixed
factorization and the compatible-assignment identity used in Lemmas 21–22.
`Mec.CtfMec.Fig2.induces_M2`, `mec_M1`, and `isPAG` check Figure 2's
projection, equivalence, and PAG on the displayed graph. [Factor identities][factor-id] ·
[Figure 2 check][figure]

## Structural zero and the joint decision

`Mec.CtfMec.Zero.lemma3` proves Lemma 3 for terminal partially marked graphs
that satisfy arrow completion. With the `Zero.Search` premises, `prop1`
proves the structural-zero equivalence of Proposition 1 for well-formed PAST
inputs with enough fresh values. The premises require no circle marks at
repeated variables, coverage of the represented maximal ancestral graphs
(MAGs), and arrow completion at each terminal graph. `prop1_mags` obtains the
equivalence over all represented MAGs directly, without a premise about the
local orientation search. The paper's local transformations and termination
claim remain separate. [Structural zero][zero] ·
[Lemma 3 and Proposition 1](https://arxiv.org/html/2612.36892v1#Thmlemma3)

`CtfLean.Graphical.nested` proves a semantic decision equivalence for finite
worlds, using the exact all-MAG structural-zero test when different response
values are required for the same variable. Unnested hard-intervention queries
are a special case of this representation. Theorem 2 concerns the printed
`ctfIDP` of Algorithm 3. That algorithm tests whether a variable is repeated
in the PAST expansion before calling `zero`. The Lean decision branches on
the demanded response values. Verification of Algorithm 3's complete control
flow, termination and returned symbolic expression requires a connection
between those representations. [Joint decision][results] ·
[Theorem 2](https://arxiv.org/html/2612.36892v1#Thmtheorem2)

## Nested queries and factual evidence

The [counterfactual unnesting identity](correa-lee-bareinboim-2021-counterfactual-identification.md#unnesting-equation)
has a separate finite-model proof in OCS. It partitions the nested event by
the realized natural-intervention assignment, as in Lemma 5.

For Theorem 3, `CtfLean.CutDecision.expansion` proves the sum of
parent-fixed counterfactual factors on the successful branch of the
`cut-reduce` specification. `CtfLean.CutGeometry.rejection` constructs
witnesses for the two graph conflicts after preparation, and
`CtfLean.CutModels.not_identified` lifts a witness to observationally
equivalent positive SCMs that disagree on the original event.
For Corollary 2, `CtfLean.Graphical.nested` combines the finite-world
reduction with the factor decision. Its worlds share the same exogenous
realization and may read a response from an earlier world. This verifies
the mathematical acceptance predicate. Parsing the paper's input syntax
and the cost of its preprocessing and search require separate proofs.
[Success sum][cut-decision] · [Conflict witnesses][cut-complete] ·
[Counterpairs][cut-models] · [Theorem 3 and Corollary 2](https://arxiv.org/html/2612.36892v1#Thmtheorem3)

For Corollary 1, `Mec.CtfMec.Factual.positive_identified_iff` proves the
conditional-to-joint equivalence on finite uniform exogenous sample spaces.
The model class and the query event are supplied. The evidence is a
satisfiable predicate on the full observed assignment, and full
observational support gives a positive denominator. Equal observational
tables fix that denominator, so the conditional and its joint numerator
are identified together. The result verifies factual normalization.
Running `ctfIDP` on the numerator and conditioning on counterfactual
evidence require separate arguments. [Factual conditioning][factual] ·
[Corollary 1](https://arxiv.org/html/2612.36892v1#Thmcorollary1)

## Complexity and proof sources

For Proposition 4, `Mec.CtfMec.Reduction.positive_iff_certificate` gives a
finite witness for positive mass, and `reduction_correct` proves the
semantic betweenness reduction. The encoding-size bounds and the
complexity-class conclusion of Proposition 4 remain separate. The
running-time bounds in Propositions 5 and 6 are outside the formalized
scope. [Structural-zero reduction][reduction] ·
[Appendix E](https://arxiv.org/html/2612.36892v1#Thmproposition4)

The port uses the lab-lean base `42f4cc950b23829a1d29634520f9bc888bad0042`
and the cumulative December 2026 graphical proof patch. Its support
modules include the generic common-row lemma for agreeing named
requirements. The [Lean toolchain](../../analysis/lean-toolchain) pins
Lean 4.36.0. Appendix D of the preprint reports the authors' own verification.
The declarations here identify the separate OCS proof scope.
[Shared common-row lemma][one-value] · [OCS analysis package](../../analysis/lakefile.toml)

Run the package build and targeted checks from the repository root.

```sh
cd analysis
lake build ParkLee2026CounterfactualPAG
lake env lean OpenCausalScienceAnalysis/Papers/ParkLee2026CounterfactualPAG/Results/MainResults.lean
lake env lean OpenCausalScienceAnalysis/Papers/ParkLee2026CounterfactualPAG/Results/FactualAxioms.lean
```

[root]: ../../analysis/OpenCausalScienceAnalysis/Papers/ParkLee2026CounterfactualPAG.lean
[tools]: ../../analysis/OpenCausalScienceAnalysis/Papers/ParkLee2026CounterfactualPAG/Graphical/Tools.lean
[merge]: ../../analysis/OpenCausalScienceAnalysis/Papers/ParkLee2026CounterfactualPAG/Graphical/MergeIndices.lean
[districts]: ../../analysis/OpenCausalScienceAnalysis/Papers/ParkLee2026CounterfactualPAG/Graphical/Districts.lean
[results]: ../../analysis/OpenCausalScienceAnalysis/Papers/ParkLee2026CounterfactualPAG/Results/MainResults.lean
[retained]: ../../analysis/OpenCausalScienceAnalysis/Papers/ParkLee2026CounterfactualPAG/Results/Retained.lean
[assignment]: ../../analysis/OpenCausalScienceAnalysis/Papers/ParkLee2026CounterfactualPAG/Results/Assignment.lean
[ordinary]: ../../analysis/OpenCausalScienceAnalysis/Papers/ParkLee2026CounterfactualPAG/Results/Ordinary.lean
[factor-id]: ../../analysis/OpenCausalScienceAnalysis/Papers/ParkLee2026CounterfactualPAG/Graphical/FactorId.lean
[figure]: ../../analysis/OpenCausalScienceAnalysis/Papers/ParkLee2026CounterfactualPAG/Graphical/Figures.lean
[zero]: ../../analysis/OpenCausalScienceAnalysis/Papers/ParkLee2026CounterfactualPAG/Graphical/Zero.lean
[cut-decision]: ../../analysis/OpenCausalScienceAnalysis/Papers/ParkLee2026CounterfactualPAG/Results/CutDecision.lean
[cut-complete]: ../../analysis/OpenCausalScienceAnalysis/Papers/ParkLee2026CounterfactualPAG/Results/CutComplete.lean
[cut-models]: ../../analysis/OpenCausalScienceAnalysis/Papers/ParkLee2026CounterfactualPAG/Results/CutModels.lean
[factual]: ../../analysis/OpenCausalScienceAnalysis/Papers/ParkLee2026CounterfactualPAG/Graphical/Factual.lean
[reduction]: ../../analysis/OpenCausalScienceAnalysis/Papers/ParkLee2026CounterfactualPAG/Graphical/Reduction.lean
[one-value]: ../../analysis/OpenCausalScienceAnalysis/Papers/ParkLee2026CounterfactualPAG/Support/MixedGraphs/PAGOneValue.lean

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | arXiv 2612.36892v1 | Source comparison of Theorems 1–3 and Algorithm 3 | `gpt-6.3-astra` | `persistent` | The identification results concern a PAG without selection and a strictly positive observational distribution. A structural zero is a separate case. |
