# Correa and Bareinboim (2025), ancestral multi-world networks

<!-- topic: Counterfactual identification -->

The companion follows July 2025 report R-115, SHA-256
`64dbee95584b97e4bd55f36bf528777d829ed5f710216bac3ac5adbf1699e7ba`.
The graphical independence route concerns recursive SCMs with mutually
independent exogenous roots whose children form bidirected cliques.
The unit-wise consistency and exclusion rules concern hard clamps.
[ICML proceedings](https://proceedings.mlr.press/v267/correa25a.html)
· [Report R-115](https://causalai.net/r115.pdf)

## Rule conditions

[RuleConditions.lean](../../OpenCausalScience/Papers/CorreaBareinboim2025/RuleConditions.lean)
proves that adding clamps matching the current solution leaves that
solution unchanged (Rule 1). Removing clamps outside the reflexive
ancestors of the response, after cutting arrows into the retained clamps,
preserves the response (Rule 3). The proof compares recursive solutions
by DAG rank. For Rule 2 the conditional independence cross product
permits removal of evidence at supported cells.

## AMWN soundness and fixed domains

[AMWN.lean](../../OpenCausalScience/Papers/CorreaBareinboim2025/AMWN.lean)
proves that a fork through an actual exogenous root maps to a private
root fork for copies of the same vertex or a shared pair root fork for
bidirected neighbors. The public CGA proof account uses this mapping
with deterministic factorization of the true ancestral multi-world
graph to infer independence from separation. The full transfer of active
paths, factorization, graphical-to-probabilistic soundness and executable
AMWN construction remain open in Lean. The soundness route also avoids
the factorization in Appendix B.4, Eq. (48), for components that can
share a root across copies.

For binary `X` in `X → Y`, Lean proves the fixed-domain independence
`Y(0) ⟂ Y(1) | X,Y` by consistency in each cell. It also gives the
unblocked shared-root fork between the two response copies in the AMWN.
This distinguishes the fixed binary domain from completeness when the
model class permits enlarged domains. The latter completeness and
completeness of the calculus remain open.
[CGA calculus assumptions and independent replay](https://github.com/snu-causality-lab/cga/blob/61cc073a94cba296da1a539e0325eec16d5e355c/docs/reference/COUNTERFACTUAL_CALCULUS.md)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | R-115, July 2025 | Source comparison of Rules 1–3 | `gpt-6.3-astra` | `persistent` | The consistency and exclusion substitutions are distinct from the graphical independence argument with independent roots. |
