# Eberhardt, Glymour and Scheines (2005), experiments for pair tests

<!-- topic: Experimental design -->

[Paper index](../paper-checks.md)

> **Author correction** · [Theorem 3.7](#bounded-interventions) · The author's erratum withdraws the worst-case necessity claim for bounded intervention sets.

Eberhardt, Glymour and Scheines distinguish three tests of a pair of vertices in a randomized experiment. A directional test targets exactly one endpoint, an adjacency test leaves both endpoints passive, and a zero-information test targets both. The Lean results concern which tests the targets make available. To interpret outcomes, the paper assumes a DAG without latent variables or selection bias and an oracle for the conditional independences implied by the DAG after removing arrows into the targets. [UAI 2005 program](https://auai.org/uai2005/posters.html) · [Paper, §§1–3](https://www.its.caltech.edu/~fehardt/papers/EGS_UAI2005.pdf)

## Lemmas 3.1 and 3.2

`single_experiment_counts` in [PairTests.lean](../../OpenCausalScience/Papers/EberhardtEtAl2005/PairTests.lean) counts $K(n-K)$ directional tests, $\binom{n-K}{2}$ adjacency tests, and $\binom{K}{2}$ zero-information tests for any $K$ targeted vertices among $n$. The same pair appears once in its category. For a directional test the implementation lists the targeted endpoint first. `directional_pair_condition_iff` connects the existence of a directional test in either orientation to the [unordered pair condition](hyttinen-eberhardt-hoyer-2013-experiment-selection.md#eq-1-the-unordered-pair-condition). `binary_design_tests_all_pairs` reuses the corresponding binary design for Lemma 3.2. With $r$ experiments, it supplies a directional test for each pair when $n\leq 2^r$. [Lemmas 3.1–3.2, p. 3](https://www.its.caltech.edu/~fehardt/papers/EGS_UAI2005.pdf#page=3)

## Figure 2

The paper's criterion for a pair requires a directional test and either an adjacency test or directional tests in both directions. `pair_tests_complete_of_conservative` derives this criterion for every pair when the design separates each pair and leaves each vertex passive in some experiment. Lean checks the three-experiment designs using seven and eight binary codes. The seven codes omit $111$ and meet the criterion (`figure2_seven_tests`). All eight codes still supply a directional test per pair, but $111$ and $000$ have neither an adjacency test nor a directional test targeting $000$ (`figure2_eight_tests`). [Figure 2 and discussion, pp. 4–5](https://www.its.caltech.edu/~fehardt/papers/EGS_UAI2005.pdf#page=4)

## Bounded interventions

Theorem 3.7 gives the experiment count $(n/k-1)+(n/(2k))\log_2 k$ for recovering the full causal DAG under a target-size cap $k<n/2$. The author's erratum retains sufficiency, withdraws worst-case necessity, and refers readers to Hyttinen et al. (2013). The Lean module covers the incidence counts and the displayed tests. Causal recovery from test outcomes and the bounded-intervention theorem are outside its scope. [Author erratum](https://www.its.caltech.edu/~fehardt/publications.html)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | UAI 2005 and Eberhardt's erratum | Source comparison of Lemmas 3.1–3.2 and Theorem 3.7 | `gpt-6.3-astra` | `persistent` | The author withdraws necessity for bounded intervention sets and retains sufficiency. Pair testing alone cannot supply that lower bound. |
