# Shpitser and Pearl (2006), joint interventional identification

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

> **Author correction** · [AAAI Corollary 3](#the-hedge-criterion) · The 2023 note replaces the arbitrary-subquery hedge condition with a criterion for the exact query.

## Lemma 6 and line 3 of ID

Compute the ancestors of the outcome set after deleting arrows into the
original intervention targets. Lemma 6 lets line 3 of ID intervene
additionally on every remaining nonancestor, at arbitrary values,
without changing the distribution of the outcomes. [AAAI 2006 proceedings, p. 1224](https://cdn.aaai.org/AAAI/2006/AAAI06-191.pdf#page=6)

[Lemma6.lean](../../OpenCausalScience/Papers/ShpitserPearl2006/Lemma6.lean)
uses the ranked binary structural model from
[Tian and Pearl's ancestral marginalization](tian-pearl-2003-q-decomposition.md#ancestral-marginalization-and-the-product-of-c-factors).
It defines ancestry by directed reachability with the original interventions
applied. The source intervenes on observed nonancestors in its causal diagram.
Lean gives a unit-level statement on an explicit DAG, so its retained outcome
event is invariant to fixing any still-free nonancestors, including latent ones
if present in that DAG.

- `extra_actions_on_free_vertices` characterizes exactly which formerly free
  vertices receive the new clamps. `original_action_preserved` holds for
  every formerly clamped vertex.
- `nonancestor_actions_preserve_response` proves equality on every exogenous
  unit for each outcome coordinate disjoint from the original intervention.
- `nonancestor_actions_preserve_mass` lifts this equality to the outcome
  distribution under the same finite rational exogenous law.
- `nonancestor_marginal_equals_extra_action` also sums an exhaustive,
  duplicate-free partition of cells in the old regime.

The proof checks line 3 for this finite model. The identification recursion,
district extraction, and its failure criterion require additional results.

## The hedge criterion

The author's 2023 note gives a counterexample to the arbitrary-subquery
condition in AAAI Corollary 3. Proposition 1 gives the criterion for the
exact input query. The note retains the soundness and completeness of ID
and credits Ema Perkovic for bringing the counterexample to the author's
attention. [Public correction, arXiv:2307.03750v1, §§3–4](https://arxiv.org/pdf/2307.03750v1#page=7)

The [2023 paper record](shpitser-2023-id-failure.md) checks the example
and the graphical obstruction to a fixing order. The separately published
[conditional identification paper](shpitser-pearl-2006-conditional-idc.md)
uses the earlier hedge criterion in its Corollary 2.

## Query and probability semantics

ID takes a known semi-Markovian causal diagram and the full observed
joint. Its query is the complete marginal intervention table
`P(Y | do(X))` for disjoint sets `X,Y`. The factor ratios require
support. The [finite-SCM Tian proof](tian-pearl-2003-q-decomposition.md#the-identify-recursion)
checks the local Identify recursion from an available causal factor
under strict positivity of the observational joint. The
[fixing record](richardson-et-al-2023-nested-markov.md#probability-kernel-fixing)
concerns the distinct quotient on a CADMG.

The [CGA implementation at `61cc073`](https://github.com/snu-causality-lab/cga/blob/61cc073a94cba296da1a539e0325eec16d5e355c/python/src/causal_graph_algorithms/identification.py)
uses the exact-query intrinsic-district criterion. The Lean record
covers the nonancestor action step, the local Identify soundness
result, and the separate finite hedge example. The full ID
implementation and the general probability-model converse for the
exact query remain separate.

The AAAI proceedings PDF has SHA-256
`33b1faab38522381de79c8a92cbdcd03f25336bd43ba917cb1677634062929bc`.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-19 | [AAAI 2006 proceedings](https://aaai.org/Papers/AAAI/2006/AAAI06-191.pdf) | Corollary 3's hedge-for-a-subquery criterion, checked against the positive binary countermodels for the strict subquery and the identified full query. | `gpt-6.2-sol` | `ultra` | [Exact-query evidence](shpitser-2023-id-failure.md) |
| 2027-01-01 | AAAI 2006 and arXiv 2307.03750v1 | Source comparison of Lemma 6, Corollary 3 and Proposition 1 of the later note | `gpt-6.3-astra` | `persistent` | The replacement concerns the exact-query hedge criterion. It leaves the ancestor reduction used in line 3 distinct. |
