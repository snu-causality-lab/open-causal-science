# Choe et al. (2026), event-time regression discontinuity and the LATT

<!-- topic: Treatment effect estimation -->

[Paper index](../paper-checks.md)

> **Verified discrepancy** · [Appendix S8, Proposition 1](#appendix-s8-proposition-1-and-lemma-1) · The displayed equalities of one-sided potential-outcome mean limits leave their values at the cutoff unrestricted.

The source is Yesong Choe, Yeahoon Kwon, Minjung Kho, Seunggeun Lee and Sanghack
Lee, *Event-time regression discontinuity for biomedical data: local average
treatment effect among the treated estimation and covariate distribution tests*,
*American Journal of Epidemiology* (2026), article kwag243. Statement numbers
refer to the publisher's supplement `Web_Material_kwag243.docx`.
[Article and supplement](https://doi.org/10.1093/aje/kwag243)

The declarations below are in
[`OpenCausalScienceAnalysis.Papers.ChoeEtAl2026.EventTimeRD`](../../analysis/OpenCausalScienceAnalysis/Papers/ChoeEtAl2026/EventTimeRD.lean).
The model takes the potential-outcome conditional means in the cohort of
eventual users as specified versions.

## Appendix S8, Proposition 1 and Lemma 1

`sharp_assignment` checks the date reorientation and `identification_limits`
matches the observed limits to the untreated left limit and treated right
limit. Proposition 1 displays equal left and right limits of each
potential-outcome mean. Its proof then uses the value at zero.
`equal_side_limits_do_not_fix_cutoff_value` keeps both limits and the observed
mean fixed while changing the untreated mean at zero.
`latt_identified_one_sided` proves the point contrast when the untreated mean
matches its left limit and the treated mean matches its right limit.
`latt_eq_on_accumulating_support` also pins down the contrast from agreement
on recorded support that approaches zero from both sides.

## Appendix S9.2, integer-day recording

The supplement reports that RTTE is recorded in integer days.
`integer_day_nonidentification` gives two models with continuous conditional
means that agree on every observed integer day and have different point
contrasts at zero. The two outcomes are deterministic given event time in
this example, so the observed conditional laws agree on the grid as well.
`integer_day_shrinking_window_eventually_empty` shows that a window with
bandwidth tending to zero loses all nonzero recorded days.
`cutoff_mass_only_gram_singular` covers a degree-one or higher local fit
whose active observations all have event time zero.

## Appendix S8, Lemma 2

`local_polynomial_intercept_tendsto` proves convergence of a one-sided
weighted local-polynomial intercept under shrinking bandwidth, convergence
to a nondegenerate Gram matrix, and vanishing weighted noise moments.
`normal_equations_consistent_in_probability` treats measurable fits whose
empirical Gram and score converge in probability to the specified moments.
`latt_consistent_in_probability` transfers convergence of the two fitted
intercepts to their difference, even for dependent fits.

## Appendix S8, Proposition 2

`covariateCDF_continuous` treats finite joint laws with continuous cells.
`covariate_marginal_weak_continuous` checks the weak-convergence statement,
and `covariate_cdf_limits_atom_free` gives agreement of the limiting CDFs
at an atom-free threshold. The finite examples separate mean continuity
from covariate balance. The Kolmogorov–Smirnov and Pearson statistic
calculations and the window examples distinguish balance on a window
from balance at the cutoff. The scope is identification, local-polynomial
consistency under the stated design conditions, and the mathematical
diagnostics. Study-specific effect estimates, test calibration, and
confidence interval coverage are empirical and inferential questions.

## Reproduce the Lean checks

From the repository root, use the pinned Lean 4.36.0 toolchain.

```sh
cd analysis
lake build
lake env lean -DwarningAsError=true FocusedAxioms.lean
```

The supplement used for the statement comparison has SHA-256
`42bf7b7d87c8fbe702d5c5f8838788f8047669c3265b0a46efe917f5a488134e`.
