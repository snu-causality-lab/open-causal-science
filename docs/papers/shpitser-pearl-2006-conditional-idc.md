# Shpitser and Pearl (2006), conditional interventional identification

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

> **Author correction** · [UAI §6, Lemma 3](#figure-1c-and-the-2007-appendum) · The 2007 Appendum withdraws the claim that Tian’s conditional identification procedure is unsound.

> **Verified counterexample** · [UAI Corollary 2 with empty conditioning](#later-hedge-criterion) · With empty conditioning, the corollary inherits the refuted arbitrary-subquery hedge condition.

## Figure 3 and the soundness of an exchange

Figure 3 moves an observed variable from the conditioning set to the
intervention when Rule 2 applies. With no further exchange, the algorithm
calls ID for the reduced joint and divides by its sum over outcome values.
Theorem 7 proves soundness of the two steps. [UAI 2006 proceedings, Figure 3 and Theorem 7](https://ftp.cs.ucla.edu/pub/stat_ser/r329-uai.pdf#page=5)

[ExchangeAndNormalize.lean](../../OpenCausalScience/Papers/ShpitserPearl2006Conditional/ExchangeAndNormalize.lean)
checks one exchange followed by normalization in the finite rational
[Rule 2 response model](pearl-1995-do-calculus.md). The prior interventions
are already applied. The joint cells in the exchanged regime and the
cellwise independence used by Rule 2 are premises.

- `action_evidence_positive_of_observational_evidence` proves that
  positive observational evidence implies positive evidence in the
  exchanged regime. The former event is a subevent of the latter after
  matching the observed and assigned value of the exchanged variable.
- `joint_sum_eq_evidence_mass` shows that summing reduced joint cells
  over a duplicate-free exhaustive list of outcome values gives the
  exchanged-regime evidence mass.
- `single_exchange_then_normalize` proves the denominator is positive
  and that the resulting quotient equals the original conditional cell.

The [Tian companion](tian-2004-conditional-effects.md#failure-agreement-with-idc)
checks the graph-level result of exhausting all Rule 2 exchanges.

## Figure 1(c) and the 2007 Appendum

Shpitser's May 2007 UCLA Appendum withdraws §6 Lemma 3's claim that
Tian's `cond-identify` is unsound. It attributes the claim to a notation
misunderstanding and presents a completeness proof using the back-door
hedge criterion. [UCLA R-329-APPENDUM](https://ftp.cs.ucla.edu/pub/stat_ser/r329-appendum.pdf)

[Figure1C.lean](../../OpenCausalScience/Papers/ShpitserPearl2006Conditional/Figure1C.lean)
replays the two algorithms on the graph with `X → Z`, `X ↔ Z`,
`W → Y`, and `Y → Z`. In the disputed query `Pₓ(w | z)`, the failed
district `{Z}` uses `Y`, the sole summed variable. Tian's `Pa({Y})`
includes `Y` itself, so Phase 3 pulls in `{Y}`. That factor also uses
`W`, making Phase 4 return `FAIL`. For the companion query `Pₓ(y | z)`,
the failed factor on `{Z}` already uses the outcome `Y`.
IDC cannot exchange `Z` in either query. Joint ID returns failure on
the induced pair `{X,Z}` and `{Z}` in both cases. [UAI 2006, Figure 1(c) and §6 Lemma 3](https://ftp.cs.ucla.edu/pub/stat_ser/r329-uai.pdf) ·
[Tian (2004), Figure 3](https://arxiv.org/pdf/1207.4161#page=7)

## Later hedge criterion

UAI Corollary 2 invokes the earlier arbitrary-subquery hedge condition.
The UAI definitions allow the conditioning set to be empty. In that
case the corollary reduces to the arbitrary-subquery test refuted by the
2023 example. This conclusion comes from comparing the two statements.
[UAI 2006 proceedings, definition and Corollary 2](https://ftp.cs.ucla.edu/pub/stat_ser/r329-uai.pdf),
[Shpitser (2023), §3 and Proposition 1](https://arxiv.org/pdf/2307.03750v1#page=7)

The [joint ID record](shpitser-pearl-2006-joint-id.md#the-hedge-criterion)
links the correction to the original AAAI Corollary 3. The 2008 JMLR
article gives a later presentation of IDC in Figure 7 and Theorems 20–22.
The same article's Theorem 19 gives the earlier arbitrary-subquery test.
[JMLR 9, Theorem 19 and the IDC presentation](https://www.jmlr.org/papers/volume9/shpitser08a/shpitser08a.pdf#page=13)

## Query and support

IDC takes a known causal diagram and the observed joint. Its target is
`P(Y | do(X), Z)` for disjoint intervention, outcome and evidence sets,
interpreted at supported evidence assignments. Rule 2 may exchange
one evidence variable `z` for an action if the outcome and `z` are
m-separated given the actions and the other evidence, after deleting
arrowheads into the current actions and directed edges out of `z`.
After the exchanges, ID operates on the reduced joint. The denominator
sums its cells over all outcomes at unchanged remaining evidence.
A hedge returned by this route belongs to the exact reduced joint.

The [CGA implementation at `61cc073`](https://github.com/snu-causality-lab/cga/blob/61cc073a94cba296da1a539e0325eec16d5e355c/python/src/causal_graph_algorithms/conditional_identification.py)
constructs the symbolic ratio. The Lean theorem checks one exchange
on the stated model and the graph-level exhaustion result linked
above. The complete pipeline from a supplied observational law to
the conditional query, including the probability necessity step,
remains open here. The
[positive finite multi-source extension](kivva-et-al-2023-conditional-general-identifiability.md)
has its own model and source premises.

The UAI PDF has SHA-256
`098b12e5792305495533b9b037ced23b87b429223a993ee9f6fd992213bf9caa`.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-19 | [UAI 2006 proceedings](https://escholarship.org/uc/item/4s66k31k) | Corollary 2 and Figure 1(a). Two positive binary models agree observationally, disagree on the reduced-without-exchange marginal, and agree on the conditional after Rule 2. | `gpt-6.2-sol` | `ultra` | [Paper record](shpitser-pearl-2006-conditional-idc.md) |
| 2027-01-01 | UAI 2006, R-329 Appendum (May 2007), arXiv 1207.4161v1 and 2307.03750v1 | Source comparison of §6, Lemma 3, Corollary 2 and the two later corrections | `gpt-6.3-astra` | `persistent` | The Appendum explicitly retracts the claim about Tian's procedure. The later hedge example bears separately on the empty-conditioning case. |
