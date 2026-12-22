# Kim et al. (2026), uniformly optimal nonparametric adjustment

<!-- topic: Adjustment -->

Jungsoo Kim, Yeo Dong Youn, Sunghyun Yoo, Sangyeon Cho and Sanghack Lee,
*Uniformly Optimal Nonparametric Adjustment: A Complete Graphical Characterization*.
The theorem and figure numbering follows [arXiv:2612.33308v1](https://arxiv.org/abs/2612.33308v1).

## Joint interventions

The Mathlib companion uses a known finite DAG without selection, a nonempty set of
observed treatments and an observed outcome reachable by a proper directed path
from the treatments. Treatment alphabets are fixed, finite and each contains at
least two states. The common law uses a full-DAG parent-kernel factorization on
standard Borel state spaces, an injective measurable real encoding of the outcome,
and the positivity and moment conditions for every valid design. Each contrast
uses a fixed nonzero coefficient row. The existence and optimizer theorems assume
at least one valid observed adjustment set.
[Law and adjustment loss](../../analysis/OpenCausalScienceAnalysis/Papers/KimEtAl2026UniformAdjustment/Adjustment/JointCommonModel.lean)

| Preprint | Checked statements |
| --- | --- |
| Theorem 1 and Lemma 8 | `Setup.runge_full_valid` and `Setup.ssr_full_valid` verify the two candidate sets' validity. `JointProjectionHiddenForbidden.adjustment_validity_projection_iff` compares valid adjustment in the full DAG and its ordinary latent projection. |
| Theorem 2, Corollary 3 and Lemma 12 | `superset_score_eq` proves almost-everywhere equality of the contrast influence scores for a valid superset with the required separation. `strict_comparisons` constructs the strict comparison witnesses in the common law, and the optimizer characterization identifies when a strict defeat of Runge's set rules out a uniform optimum. |
| Lemma 9 | `JointVarianceMoves.add_covariates` and `remove_covariates` prove the contrast variance inequalities under their conditional independence and moment premises. |
| Theorem 4 | `JointCommonModel.existence_iff`, `uniformly_optimal_means_iff` and `uniformly_optimal_contrast_iff` prove the characterization by Conditions I and II and specify every optimum for both criteria. |
| Proposition 6 and Lemma 19 | `terminal_feasibility` gives the terminal graph separation test for including a required set. `available_valid`, `exists_available_superset` and `maximal_available` check the sets made available by cuts. |
| Proposition 20 | `finds_violation_iff` equates failure of Condition I with a cut that makes a violating path available. |
| Theorem 7 | `accepts_iff` connects the all-cuts acceptance test to the graphical conditions. `proper_means_output` and `proper_contrast_output` check the returned inclusion-least optimum or `none`. `run_none_of_infeasible` checks initial rejection for a ranked DAG with a proper directed path and no valid set. |

[Characterization](../../analysis/OpenCausalScienceAnalysis/Papers/KimEtAl2026UniformAdjustment/Adjustment/JointProperOutcomeCharacterization.lean)
· [Hidden-cut specification](../../analysis/OpenCausalScienceAnalysis/Papers/KimEtAl2026UniformAdjustment/Adjustment/JointHiddenCutSpecification.lean)
· [Return-value theorems](../../analysis/OpenCausalScienceAnalysis/Papers/KimEtAl2026UniformAdjustment/Adjustment/JointHiddenCutAlgorithm.lean)

## Hidden-cut computation

`JointHiddenCut.run` searches all cuts on the original hidden vertices, with
feasibility and Condition II checked before the cut loop. `standardSpace_card`
counts \(2^h\) assignments and `search_probes_le` bounds probes of prepared tables.
The preprint's reduction to hidden roots, the further free-component reduction,
and the end-to-end running-time bound remain outside these checks. Theorem 5's
complexity-class reduction and the joint adjustment-information equivalence are
also outside their scope.

The execution examples check infeasibility, an empty optimum, an optimum with an
adjustment vertex, and two Condition I violations in prepared tables. A separate
check on the preprint's Figure 3 uses OCS m-separation. Among the 16 subsets
of the allowed vertices, a set fails precisely when it includes \(V_5\) and at
least one of \(V_2,V_3\). The check confirms separation of \(V_2\) from treatment
given \(V_1\) and compares the two possible additions \(V_3,V_5\) to the Runge set
\(\{V_1,V_2\}\).
[Examples](../../analysis/OpenCausalScienceAnalysis/Papers/KimEtAl2026UniformAdjustment/HiddenCutExamples.lean)

From the repository root:

```sh
cd analysis
lake build
lake env lean OpenCausalScienceAnalysis/Papers/KimEtAl2026UniformAdjustment/HiddenCutExamples.lean
lake env lean FocusedAxioms.lean
```
