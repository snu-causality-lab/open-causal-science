# Lee, Correa and Bareinboim (2019), gID erratum

<!-- topic: Identification -->
<!-- index-anchor: lee-correa-and-bareinboim-2019-gid-erratum -->

[Paper index](../paper-checks.md)

> **Author correction** · [Definition 4 and Appendix A](#the-july-2022-erratum) · R-46e adds input positivity to Definition 4 and revises the upper and bottom structural equations.

## The July 2022 erratum

The July 2022 R-46e adds positivity of the supplied distributions to Definition 4 and updates the upper and bottom equations. Lean evaluates the upper model directly with (A.2) and checks the frontier toggle and biased root noise. The [erratum review](../errata-reviews/graphs-and-identification.md#lee-correa-and-bareinboim-2019) describes the checked assumptions for supplied-law positivity and agreement, and for target root parity. [UAI 2019 paper](https://proceedings.mlr.press/v115/lee20b.html) · [July 2022 erratum](https://causalai.net/r46e.pdf)

## Positivity and the later gID problem

Kivva et al. (2022), §3, give a structural-zero example for the original
formulation and use strict positivity of the full observational law
for their alternative completeness proof. R-46e states positivity of
the supplied experimental or observational laws. If observation is
absent from the inputs, positivity of those supplied laws and of the
full observational law impose different conditions. The checked
equations in R-46e cover named parts of the thicket construction.
General completeness under either positive model class has not been
derived from those Lean results.
[Kivva et al. (2022), Definitions 4–5 and §3](https://proceedings.mlr.press/v180/kivva22a/kivva22a.pdf#page=4)

The separate multi-domain transportability proof uses extended
s-thickets. Kivva, Etesami and Kiyavash's 2023 supplement §2.1
identifies two additional positivity issues in that construction
and limits its discussion of the possible reach of the R-46e
fix to ordinary s-thickets. The
[current positive gID record](kivva-et-al-2022-general-identifiability.md#exact-sources-and-district-assembly)
follows Kivva et al.'s exact-source criterion.
[Lee et al. (2020), R-53](https://causalai.net/r53.pdf) ·
[Kivva et al. (2023), supplement §2.1](https://proceedings.mlr.press/v216/kivva23a/kivva23a-supp.pdf#page=35)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-19 | [UAI 2019 proceedings and July 2022 R-46/R-46e](https://proceedings.mlr.press/v115/lee20b.html) | Figure 2 prose, caption and positive finite witnesses, and the supplied-law positivity and construction changes in R-46e. | `gpt-6.2-sol` | `ultra` | [The July 2022 erratum](#the-july-2022-erratum) |
| 2027-01-01 | UAI 2019, PMLR 115 and R-46e (July 2022) | Source comparison of Definition 4 and Appendix A | `gpt-6.3-astra` | `persistent` | The erratum states positivity for supplied distributions and revises structural equations. Later positive-model gID uses its own domain. |
