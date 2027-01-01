# Kivva, Etesami and Kiyavash (2023), conditional generalized identification

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

## Exact query and maximal exchange

Definition 6 uses pairwise disjoint intervention, outcome and evidence
sets `X,Y,Z` in a known ADMG. The inputs are complete hard-experiment
kernels `Q[A]` as in the
[positive finite gID problem](kivva-et-al-2022-general-identifiability.md#exact-sources-and-district-assembly).
The model has finite observed domains and a strictly positive
observational law. The target is the whole conditional kernel
`P(Y | do(X), Z)`, at every assignment of all three sets.

Theorem 2 and Equation (5) determine the maximal set `W` of evidence
coordinates admitted by Rule 2. The singleton test separates the
outcomes `Y` from the candidate `z` given `X ∪ (Z ∖ {z})`, after
deleting arrowheads into `X` and directed arrows out of `z`.
Theorem 3 reduces the conditional query to the joint
`P(Y, Z ∖ W | do(X ∪ W))`. The sufficient direction divides each
recovered joint cell by its sum over outcomes at the same remaining
evidence. The converse requires positive models proving
nonidentification of the conditional when the reduced joint fails.
[UAI 2023, Definition 6](https://proceedings.mlr.press/v216/kivva23a/kivva23a.pdf#page=4) · [Theorems 2–4 and Eq. (6)](https://proceedings.mlr.press/v216/kivva23a/kivva23a.pdf#page=5)

The [Lean Rule 2 calculation](shpitser-pearl-2006-conditional-idc.md#figure-3-and-the-soundness-of-an-exchange)
checks a supported exchange with its cellwise independence and a
normalization. The [gID assembly](kivva-et-al-2022-general-identifiability.md#exact-sources-and-district-assembly)
checks the local source plans and their product and sum. An end-to-end
proof of maximal Rule 2 exchange and positive finite conditional
necessity remains open in OCS.

## Algorithm 1, MaxBI line 5

The printed line uses `Z` as an endpoint set and cuts the outgoing
edges of the other evidence vertices. The singleton Rule 2 test uses
`{z}` as the endpoint and cuts the outgoing edges of that same vertex.
For the graph `Z → Y` and the sole candidate `Z`, the candidate cut
removes the edge while the complement cut leaves it.
[Rule 2, PDF p. 3](https://proceedings.mlr.press/v216/kivva23a/kivva23a.pdf#page=3) ·
[Printed Algorithm 1, PDF p. 5](https://proceedings.mlr.press/v216/kivva23a/kivva23a.pdf#page=5)

[CGA source `61cc073`](https://github.com/snu-causality-lab/cga/blob/61cc073a94cba296da1a539e0325eec16d5e355c/python/src/causal_graph_algorithms/conditional_generalized_identification.py)
uses the singleton test and records any nonidentification witness for
the reduced joint with the declared sources. Its [fixture](https://github.com/snu-causality-lab/cga/blob/61cc073a94cba296da1a539e0325eec16d5e355c/tests/fixtures/papers/kivva_2023_cgid.json)
records the line comparison and Figure 2, where the conditional is
identified and the unreduced numerator and denominator are not.
The fixture and Python tests belong to CGA.

## Earlier completeness arguments

The supplement §2 distinguishes Lee et al.'s extended s-thicket
positivity issue from the loss of a retained conditioning coordinate
in a Correa et al. replacement calculation. The
[Correa et al. companion](correa-lee-bareinboim-2021-counterfactual-identification.md#retained-evidence-in-the-completeness-calculation)
reproduces the historical calculation and separately checks the
relevant algebra in the March 2025 revision of R-79.
[Supplement §2, PDF pp. 35–37](https://proceedings.mlr.press/v216/kivva23a/kivva23a-supp.pdf#page=35)

The proceedings PDF has SHA-256
`b2a8c542357b2b0b1a2e6828d118ebf8e21294e8164908a181c23b2979daad56`.
The supplementary PDF has SHA-256
`6911beb75ee5e2d9288283f2b819e050fc6bb17d5be70d06240a15360332b594`.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | UAI 2023, PMLR 216 and supplement | Source comparison of Definition 6, Theorems 2–4 and Algorithm 1 | `gpt-6.3-astra` | `persistent` | MaxBI line 5 uses the evidence set and the complement cut. The singleton exchange in the text tests the candidate itself. |
