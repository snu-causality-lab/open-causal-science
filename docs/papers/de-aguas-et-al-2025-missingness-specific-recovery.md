# de Aguas et al. (2025), recovery under missingness-specific independence

<!-- topic: Missing data -->

[UAI 2025, Causal Inference amid Missingness-Specific Independences and Mechanism Shifts](https://proceedings.mlr.press/v286/aguas25a.html)

## Recovery by mixing missingness patterns

Proposition 4 recovers the outcome distribution under treatment by averaging a pattern-specific adjustment formula over the natural missingness patterns. The adjustment set can vary by pattern. The natural average treatment effect (NATE) averages the pattern-specific mean contrasts using the same pattern probabilities. [Proposition 4, Equations (5)–(8), pp. 37–38](https://raw.githubusercontent.com/mlresearch/v286/main/assets/aguas25a/aguas25a.pdf#page=7)

[MissingnessPatternMixture.lean](../../OpenCausalScience/Papers/DeAguasEtAl2025/MissingnessPatternMixture.lean) proves the finite rational forms of Equations (5) and (6) in `recover_intervention` and `recover_pattern`. Each pattern has its own covariate state space. The premises state separate stability of the pattern and selected covariate distributions, insertion of the complete-response condition followed by marginalization, insertion of the mechanism-shift response condition, and exchange of treatment intervention with observation.

`recover_nate` derives Equation (7) by taking finite outcome expectations and distributing a treatment contrast over the pattern weights. The supplied kernels represent supported conditional probabilities, and the lists represent finite supports. Deriving the stated kernel equalities from the labeled missingness graphs and conditions (i)–(v), including the scope of do-calculus Rules 1 and 2, remains open here. The FATE and estimation results are separate statements.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | UAI 2025, PMLR 286 | Source comparison of Proposition 4 and title | `gpt-6.3-astra` | `persistent` | The mixture averages over missingness patterns. The PMLR title says “Independences” while the PDF says “Independencies”. |
