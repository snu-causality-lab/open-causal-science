# Li et al. (2025), local covariate selection

<!-- topic: Adjustment -->

LSAS searches Markov blanket subsets for the R1 and R2 witnesses of
Theorems 2–3. Its causal interpretation assumes an exact CI oracle for a
faithful acyclic latent-variable model without selection, with all other
observed variables nondescendants of the treatment and outcome and the
outcome not a cause of treatment. [NeurIPS paper and appendix](https://proceedings.neurips.cc/paper_files/paper/2025/file/b43a0e8a35b1c044b18cd843b9771915-Paper-Conference.pdf)

## Sufficient rules and examples

[LocalSufficientRules.lean](../../OpenCausalScience/Papers/LiEtAl2025/LocalSufficientRules.lean)
proves `local_rule_sound`: a local positive rule application inherits the
corresponding global rule's guarantee from Entner, Hoyer and Spirtes,
Theorem 2, given eligibility of the local witnesses and conditioning sets.
The theorem takes the global rules as premises. The Lean formulation
allows empty conditioning in R1 and asks for no witness in R2(i).
Two concrete graphs check these CI premises by simple path enumeration. [EHS Theorem 2](https://proceedings.mlr.press/v31/entner13a.pdf)

## Witness and conditioning-set requirements

[Theorems 2–3](https://proceedings.neurips.cc/paper_files/paper/2025/file/b43a0e8a35b1c044b18cd843b9771915-Paper-Conference.pdf#page=6) allow an empty conditioning set.
Theorem 3 quantifies over a witness in `MB(X) ∖ {Y}` before listing
both R2 alternatives. [Algorithm 1, lines 3–10](https://proceedings.neurips.cc/paper_files/paper/2025/file/b43a0e8a35b1c044b18cd843b9771915-Paper-Conference.pdf#page=7) places
both tests inside that witness loop.

| Case | Printed rule and loop | Released implementation | Lean check |
| --- | --- | --- | --- |
| Isolated X, W → Y | No witness exists, so the loop skips R2(i). | Returns zero when Y is absent from X’s blanket. | `r2i_has_no_witness_requirement` checks marginal separation. |
| S → X → Y | R1 permits the empty set. | The R1 search starts at size one and misses it. | `r1_accepts_empty_conditioning` checks both CI premises. |

The [conference supplement](https://proceedings.neurips.cc/paper_files/paper/2025/file/b43a0e8a35b1c044b18cd843b9771915-Supplemental-Conference.zip) and
[`LSAS.py` at `213c04d`, lines 174–216](https://github.com/zhengli0060/LSAS_NeurIPS_2025/blob/213c04d69136f171c8fb6c8323bf8e205e4c1d3a/LSAS.py#L174-L216)
use the same tests. The isolated case concerns Theorem 4 and the claim
on [pp. 7–8](https://proceedings.neurips.cc/paper_files/paper/2025/file/b43a0e8a35b1c044b18cd843b9771915-Paper-Conference.pdf#page=7) that the available CI information cannot
decide the effect. An algorithm can still return no decision in that case.

## The path in Appendix D.4

The `shielded_collider_review` check uses `S → B → X`, `B ↔ Y`, and
`X ↔ Y`. In this graph a potential discriminating path from a vertex
nonadjacent to `Y` through `X` must be `S,B,X,Y`. Its interior `B`
is not a directed parent of `Y`. Appendix D.4 Scenario 2 Case 2 uses
the existence of a discriminating path to pass from a compelled shielded
collider to an R2 witness. In the reviewed example R2(ii) still succeeds
with `S` and the empty set. The check identifies which path premise
fails in the fixture. Necessity of the corrected rules and general
Markov blanket locality remain open here.
[CGA fixtures](https://github.com/snu-causality-lab/cga/blob/61cc073a94cba296da1a539e0325eec16d5e355c/tests/fixtures/papers/li_2025_lsas.json)
· [CGA exact-oracle tests and scope](https://github.com/snu-causality-lab/cga/blob/61cc073a94cba296da1a539e0325eec16d5e355c/docs/reference/LSAS_SELECTION.md)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | NeurIPS 2025, LSAS.py 213c04d and AISTATS 2013 | Source comparison of Theorems 2–4, Algorithm 1 and released lines 174–216 | `gpt-6.3-astra` | `persistent` | **Corrected.** Separated the printed witness quantifier from the implementation's size-one R1 start. The two released code files agree after line-ending normalization. |
