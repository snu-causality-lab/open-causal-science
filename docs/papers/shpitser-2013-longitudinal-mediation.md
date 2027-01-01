# Shpitser (2013), recanting districts in longitudinal mediation

<!-- topic: Path-specific effects -->

[Paper index](../paper-checks.md)

Definition 2 restricts the ADMG to the non-treatment ancestors of the
outcome along paths avoiding treatment. A district is recanting if the
same treatment has a selected proper path and an excluded proper
path to the outcome, with both first successors in that district.
The first successors may be the same vertex. A proper path encounters
a treatment only at its start. [Cognitive Science 37, Definition 2](https://doi.org/10.1111/cogs.12058)

[RecantingDistrict.lean](../../OpenCausalScience/Papers/Shpitser2013/RecantingDistrict.lean)
proves `mem_ancestralRegion_iff` for the directed reachability used to
build the region. The Boolean checker searches for paths from each
treatment, with membership in the selected set supplied by the caller.
`mem_suffixes_iff` proves completeness of the finite directed suffix
search. `recants_eq_true_iff` proves that the checker returns true
exactly for Definition 2 on finite ADMGs, including bows. It matches
paths using the first successor and the full continuation.

## Figures 4 and 5

[LongitudinalExamples.lean](../../OpenCausalScience/Papers/Shpitser2013/LongitudinalExamples.lean)
uses the directed and bidirected edges shown in the three panels.
In each panel the ancestor region is `{L₁,M₁,L₂,M₂,Y}`.

| Panel | Lean result |
| --- | --- |
| Figure 4 | The green paths have no recanting district. |
| Figure 5(a) | The added `L₂ ↔ M₂` places the first successors of `A₁ → M₂ → Y` and `A₁ → L₂ → Y` in `{L₁,L₂,M₂,Y}`. The first path is selected and the second is excluded. |
| Figure 5(b) | The added `M₁ → L₂` gives `A₀ → M₁ → Y` a proper excluded counterpart `A₀ → M₁ → L₂ → Y`. Both start through the singleton district `{M₁}`. |

[Journal article, Figures 4–5](https://onlinelibrary.wiley.com/doi/full/10.1111/cogs.12058)

## Path selection and edge coloring

Journal §3 describes the selected paths as the proper paths made entirely
of green arrows. Definition 2 takes a subset of the proper paths as input.
In arXiv v2 Appendix A.3 the color of an arrow is green if it occurs on
any selected path, and the counterfactual recursion then reads the arrow
colors. Reconstructing all-green paths from those colors preserves a
literal selection if it already contains every proper path made entirely
of its selected arrows.
[Journal §§3–4](https://onlinelibrary.wiley.com/doi/pdfdirect/10.1111/cogs.12058)
· [Appendix A.3](https://arxiv.org/pdf/1205.0241v2#page=48)

[EdgeColoring.lean](../../OpenCausalScience/Papers/Shpitser2013/EdgeColoring.lean)
proves that every selected path is all-green in the induced coloring.
For the chain `A → B → C` with outcomes `{B,C}` and only `(A,B,C)`
selected, the literal criterion gives district `{B}` using the excluded
path `(A,B)`. Both arrows are green under A.3, so the all-green
reconstruction includes `(A,B)` and the criterion finds no recanting
district for that reconstructed selection.

Appendix A.6 starts its construction of Eq. (4) from a green and a blue
arrow from the same treatment into the district. In the journal's
Figure 5(b), the two proper paths used for the singleton district
`{M₁}` share the green first arrow `A₀ → M₁`. They differ in the
color of their continuations. Which additional argument covers this
case in the probability-level proof is open here. An earlier comparison of the published
Data S1 supplement recorded the same edge-color recursion in A.3 and the
same two-arrow premise for Eq. (4) and Lemma 2 in A.6 as arXiv v2.
That comparison recorded this SHA-256 for the Wiley PDF
`612a4cd2299d8aebf99c0c9be654eec090bd3b218f009609ce283ffa076dbcbf`.
[Published supplement, pp. 6 and 10–15](https://onlinelibrary.wiley.com/action/downloadSupplement?doi=10.1111%2Fcogs.12058&file=cogs12058-sup-0001-supplement.pdf#page=10)
· [arXiv v2, Appendix A.6](https://arxiv.org/pdf/1205.0241v2#page=52)
· [Journal Figure 5](https://onlinelibrary.wiley.com/doi/full/10.1111/cogs.12058)

The author's 2020 review explains a DAG example with a shared first
arrow and a later branch. The recursion uses both the active and the
baseline potential outcome of the same mediator. This explains how a
first arrow shared by the two paths can give a recanting witness.
[Shpitser 2020, §4.2](https://numdam.org/item/JSFS_2020__161_1_91_0.pdf#page=13)

The paper's Theorem 3 connects the absence of a recanting district to
representation in terms of interventional densities. When that
condition holds, Theorem 4 connects identification from observations
to standard ID for the total effect. The Lean result here checks the
graphical criterion and its examples. The general interventional density formula and the probability-level
conclusions in the presence of hidden confounding come from the paper.
[Journal article, Theorems 3–4](https://onlinelibrary.wiley.com/doi/pdfdirect/10.1111/cogs.12058)

## Active treatment through one mediator

[SimpleMediation.lean](../../OpenCausalScience/Papers/Shpitser2013/SimpleMediation.lean)
checks the fully observed graph with arrows $A \to M$, $M \to Y$
and $A \to Y$. Assigning $a$ on $A \to M$ and $a'$ on
$A \to Y$ gives
$\sum_m P(m\mid a)P(y\mid a',m)$.
`identified_path_mass` derives this equality by summing the
[edge g-formula](shpitser-tchetgen-tchetgen-2016-intervention-hierarchy.md)
over the natural root and mediator values in a binary SCM with
independent vertex noises and supported observational conditionals.
Identifying the district factors in the presence of hidden confounding
and the general conclusion of Theorem 4 remain open here.

## Joint path responses in fully observed DAGs

[ObservedPathFormula.lean](../../OpenCausalScience/Papers/Shpitser2013/ObservedPathFormula.lean)
composes recursive path substitution with the edge g-formula in a
finite binary SCM with independent vertex noises.
`path_row_eq_edge_row` checks joint substitution when every outcome's
live directed suffixes agree with the same edge setting.
`path_marginal_eq_observed_formula` identifies the sum over supported
full rows extending an outcome assignment. The general district
formula in the presence of hidden confounding remains open.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | Cognitive Science 37 (2013), arXiv 1205.0241v2 and 2020 review | Source comparison of Definition 2, Appendix A.6 and the shared-first-edge example | `gpt-6.3-astra` | `persistent` | **Open.** The preprint and the later review support the path distinction. The Wiley supplement was unavailable. Recheck the recorded supplement hash and its two-arrow premise. |
