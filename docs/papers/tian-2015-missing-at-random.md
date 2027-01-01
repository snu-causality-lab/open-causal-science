# Tian (2015), missing at random in graphical models

<!-- topic: Missing data -->

[Paper index](../paper-checks.md)

The paper compares Rubin's missing-at-random condition with three
variable-level conditions: MAR\* (Definition 1), MAR+ (Definition 2) and
the graphical condition G-MAR (Definition 4). Theorem 1 relates them in an
m-graph. The Lean statements follow the AISTATS 2015 proceedings version
(PMLR volume 38, pages 977–985), with the PDF's page numbering. The paper
writes `R_V = 1` when `V` is missing. [AISTATS 2015, Definitions 1–2 and Proposition 1](https://proceedings.mlr.press/v38/tian15.pdf#page=4) ·
[Definition 4 and Theorem 1](https://proceedings.mlr.press/v38/tian15.pdf#page=5)

## M-graphs and G-MAR

[MGraph.lean](../../OpenCausalScience/Papers/Tian2015/MGraph.lean) defines an
m-graph as a DAG whose vertices are observed (`V_o`), partially observed
(`V_m`), latent (`U`) or indicators (`R`). Each partially observed vertex has
its own indicator, and indicators have only indicator children. The
structure also allows indicator vertices that belong to no variable; every
theorem below holds in that generality. `GMAR` says that no vertex of
`V_m ∪ U` is a parent of an indicator. `gmar_iff_separated` proves that this
holds exactly when `V_o` d-separates `R` from `V_m ∪ U`. The forward
direction is the graphical step in the proof of Theorem 1, item 1.
`gmarCheck_iff` proves the executable test correct.
[Section 3](https://proceedings.mlr.press/v38/tian15.pdf#page=3)

[Figures.lean](../../OpenCausalScience/Papers/Tian2015/Figures.lean) checks
that Figures 1(a), 2(a) and 3(a) are G-MAR and that Figure 3(b), with the
arrow `X → R_X`, is not.

## From G-MAR to MAR+ and MAR\*

[VariableLevelMAR.lean](../../OpenCausalScience/Papers/Tian2015/VariableLevelMAR.lean)
works with a finite rational distribution on assignments that give every
vertex a value in one type `A`. An indicator equal to a designated value
`missing` marks a missing entry, and `missingAt` reads the pattern of an
assignment. `MARPlus` is the independence `R ⊥ (V_m ∪ U) | V_o`.
`MARStar` asks for `R ⊥ (V_mis ∪ U) | V_obs` for the pattern of every
assignment of positive mass. These are the possible patterns of
Definition 1, those with `P(r, v, u) > 0` for some `v` and `u`.

`Compatible` states the paper's compatibility condition: every d-separation
between disjoint vertex sets implies the corresponding conditional
independence. This is the global directed Markov property restricted to
disjoint sets. Under this hypothesis `mar_plus_of_gmar` proves Theorem 1,
item 1. `mar_star_of_mar_plus` proves Proposition 1, item 1 (Theorem 1,
item 2) by weak union, for every finite distribution and with no further
premise. Under compatibility, `mcar_of_gmar_of_no_observed` checks the remark
after Definition 4: with `V_o = ∅`, G-MAR gives `R ⊥ (V ∪ U)`.

## The converse directions

`mar_plus_of_all_missing` proves Proposition 1, item 3: if the pattern with
every variable of `V_m` missing has positive probability, then MAR\* gives
MAR+.

Proposition 1, item 2, and Theorem 1, item 3(a), iterate the appendix's
generalized intersection rule over all possible patterns.
`generalized_intersection` derives Lemma 1 from decomposition, contraction
and the intersection rule on triples inside `V`. As the appendix notes,
`set_independence_intersection` needs only a positive margin on the last
three blocks. The iteration ends at MAR+ only if every variable of `V_m`
is missing in some possible pattern. This is the paper's definition of
`V_m`, and the proof's last sentence uses it. The Lean theorems state it as
the hypothesis `MissingSomewhere`.
[Lemma 1](https://proceedings.mlr.press/v38/tian15.pdf#page=8)

`mar_plus_of_mar_star_positive` proves Proposition 1, item 2, from
`SubstantivePositive`, which requires positive probability for every
assignment of values in `A` to `V_o ∪ V_m`. With variable-specific value
sets this is stronger than positivity of `P(V)` on its own state space.
`DAGFaithful` requires both directions between conditional independence and
d-separation. `mar_plus_of_mar_star_faithful` and `gmar_of_mar_plus` prove
Theorem 1, items 3(a) and 3(b). `gmar_mar_plus_mar_star_of_faithful`
collects item 3. Positivity and faithfulness enter only these converse
theorems, and each is a separate hypothesis.

## What the m-graph does not decide

Rubin's MAR, Eq. (2), is an event-level condition on the distribution and is
not formalized here. The Lean results give only sufficient conditions on
the variable level: compatibility and G-MAR give MAR+, and MAR+ gives MAR\*.
The paper notes that MAR\* is strictly stronger than MAR. Its conclusion to
Section 4 points to Example 2, Eq. (3), a MAR model whose m-graph would not
be G-MAR. Whether a given distribution is MAR therefore cannot be read off
its m-graph. Faithfulness makes G-MAR equivalent to MAR+ and MAR\*, not to
MAR.

## Not covered

Local MAR (Definition 3), Proposition 2, Theorem 1, item 4, the enriched
m-graph and the testability results of Section 5 are not formalized.
[Mohan, Pearl and Tian (2013)](mohan-et-al-2013-missing-data.md) use MAR+ as
their definition of MAR. Related records:
[Mohan and Pearl (2014)](mohan-pearl-2014-missing-data-testability.md) ·
[Saadati and Tian (2019)](saadati-tian-2019-m-adjustment.md)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | AISTATS 2015, PMLR 38 | Source comparison of Definitions 1, 2 and 4 and Theorem 1 | `gpt-6.3-astra` | `persistent` | **Corrected.** Lemma 1 is in the appendix on PDF p. 8. The graphical and variable-level conditions have different premises. The cited implications are interpreted in the m-graph model. |
