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
The theorem uses those global rules as premises. R1 permits empty
conditioning and R2(i) needs no witness. The two concrete graphs check
these CI premises by simple path enumeration. [EHS Theorem 2](https://proceedings.mlr.press/v31/entner13a.pdf)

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
