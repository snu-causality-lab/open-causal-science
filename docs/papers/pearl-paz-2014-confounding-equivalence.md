# Pearl and Paz (2014), confounding equivalence

<!-- topic: Adjustment -->

[Paper index](../paper-checks.md)

> **Verified discrepancy** · [Figure 1 caption, journal p. 79](#figure-1) · The pair in the caption, `T = {V₁, W₂}` and `Z = {V₂, W₂}`, satisfies Theorem 1's conditions. The pair in the text uses `Z = {V₂, W₁}` and fails them.

The Lean statements follow UCLA Technical Report R-343w (October 2013).
The Figure 1 caption and Section 4 discrepancies appear in the 2014
journal reprint as well. Page numbers refer to R-343w unless the journal
page is specified. For discrete variables, `T ∼ Z` means that the adjustment estimands
`A(x, y, T) = Σ_t P(y | x, t) P(t)` and `A(x, y, Z)` agree for all `x, y`
(Definition 1, Equation (2)).
[Journal article](https://doi.org/10.1515/jci-2013-0020) ·
[Journal reprint](https://ftp.cs.ucla.edu/pub/stat_ser/r343w-reprint.pdf) ·
[Technical report R-343w](https://ftp.cs.ucla.edu/pub/stat_ser/r343w.pdf)

## Adjustment estimands

[Adjustment.lean](../../OpenCausalScience/Papers/PearlPaz2014/Adjustment.lean)
defines `adjustment`, Equation (1) for observables of a finite rational
distribution, with the sum over the values the covariates take on the atoms.
The weights need not sum to one; both estimands then scale by the total mass,
which leaves c-equivalence unchanged. Rational division by zero returns zero,
so a stratum with `P(x, z) = 0` contributes zero, where the paper divides by
`P(x, t)` without comment. The theorems therefore assume `Overlap` for the
conditioning set they divide by: every treatment value of positive
probability has positive probability in every stratum of positive
probability. Strictly positive distributions satisfy it. Each result below
holds for every finite rational distribution and all discrete observables.
[Equations (1)–(2)](https://ftp.cs.ucla.edu/pub/stat_ser/r343w.pdf#page=2)

`adjustment_eq_of_independent` is Theorem 1: (i) `X ⊥ Z | T` and
(ii) `Y ⊥ T | X, Z`, with `Overlap` for `T`, give
`A(x, y, T) = A(x, y, Z)`. `c_equivalent_of_corollary` is Corollary 1.
`adjustment_eq_of_blanket` is Lemma 2 read statistically: if `S'` is a
function of `S` and `X ⊥ S | S'`, then `S ∼ S'`. `c_equivalent_of_common`
proves the sufficiency of condition 1 of Theorem 2 in this statistical form.
If the intersection `S_I` is a function of both `Z` and `T` and
`X ⊥ (Z, T) | S_I`, then `S_I` is a common blanket and `Z ∼ S_I ∼ T`. This is
the first step in the proof of Lemma 3, so uniqueness of Markov boundaries
is not needed. `c_equivalent_of_set_subset` is Theorem 4 (set–subset
equivalence), assuming `Overlap` for `T` and for `T ∪ S₁ ∪ S₂`.
[Theorem 1](https://ftp.cs.ucla.edu/pub/stat_ser/r343w.pdf#page=5) ·
[Corollary 1](https://ftp.cs.ucla.edu/pub/stat_ser/r343w.pdf#page=6) ·
[Lemmas 2–3 and Theorem 2](https://ftp.cs.ucla.edu/pub/stat_ser/r343w.pdf#page=7) ·
[Theorem 4](https://ftp.cs.ucla.edu/pub/stat_ser/r343w.pdf#page=13)

## Graphical conditions

[Graphical.lean](../../OpenCausalScience/Papers/PearlPaz2014/Graphical.lean)
represents vertex sets of a finite DAG as lists. `(a ⊥ B | C)_G`
(`SeparatedFromList`) means that `C` d-separates `a` from each member of `B`
outside `C`. The d-separation is the shared active-path relation, decided by
`DAG.dSeparated` from [Verma and Pearl (1990)](verma-pearl-1990-dag-equivalence.md).
`BackDoor` is Definition 6 with Equation (6): no member is a descendant of
`X`, and `(X ⊥ Y | S)` holds in `G` without the arrows out of `X`.
`IsBlanket` is Definition 7. `markovBoundary` is the removal procedure of
Section 4, which deletes members d-separated from `X` by the remaining
members until none is left. `conditionOne` and `cEquivalenceTest` are
condition 1 and the two-condition test of Theorem 2. `separatedFromList_iff`,
`backDoor_iff`, `isBlanket_iff` and `isDescendant_iff` relate the Boolean
tests to the predicates.
[Definition 6](https://ftp.cs.ucla.edu/pub/stat_ser/r343w.pdf#page=4) ·
[Section 4](https://ftp.cs.ucla.edu/pub/stat_ser/r343w.pdf#page=9)

`c_equivalent_of_separated` connects condition 1 to distributions. Write
`Z = S_I ++ Z'` and `T = S_I ++ T'`. If `(X ⊥ (Z' ∪ T') | S_I)_G`, then
`Z ∼ T` in every distribution on the vertex coordinates that satisfies
`Markov G` and `Overlap` for `X` and `S_I`. `Markov` is an explicit
hypothesis: whenever `(a ⊥ B | C)_G`, the coordinate of `a` is independent
of the coordinates of `B` given those of `C`. Markov compatibility
(Definition 3) is the local property. The global property follows from it
by the result recorded for
[Lauritzen et al. (1990)](lauritzen-et-al-1990-directed-markov-fields.md),
but the repository does not yet derive it for an arbitrary supplied joint
distribution. As the proof of Theorem 3 notes, condition 1 needs no
restriction to non-descendants of `X`. The theorem lists `S_I` first in both
sets; that reordering a list leaves the estimand unchanged is not proved.

## Figure 1

[Figures.lean](../../OpenCausalScience/Papers/PearlPaz2014/Figures.lean)
checks the claims about Figure 1 (p. 6), whose arrows are `W₁ → W₂`,
`W₁ → X`, `W₂ → Y`, `V₁ → V₂`, `V₁ → X`, `V₂ → Y` and `X → Y`.
`theorem_one_pair` proves (i) and (ii) of Theorem 1 for `T = {V₁, W₁}`,
`Z = {V₂, W₂}`. `admissible_pair_outside_corollary` proves that
`T = {V₁, W₂}` and `Z = {V₂, W₁}` satisfy the back-door criterion while
neither `C*` nor `C**` holds. `w1_subset_pair` proves that `{W₁}` and
`{W₁, W₂}` fail the back-door criterion while `C*` holds, and
`w1_c_equivalent` turns this into `{W₁} ∼ {W₁, W₂}` for every distribution
with `Markov` for the figure and `Overlap` for `X` and `W₁`.
`failing_pairs` proves that `{W₁, W₂}` versus `{W₂}` and `{W₁}` versus
`{W₂}` fail the test of Theorem 2, and that for `T = {W₁}`, `Z = {W₂}`
condition (i) holds and (ii) fails. `set_subset_example` proves (i′) and
(ii′) of Theorem 4 for `T = {V₁, W₂}`, `S₁ = {V₂}`, `S₂ = {W₁}` (p. 14).
[Figure 1](https://ftp.cs.ucla.edu/pub/stat_ser/r343w.pdf#page=6)

The caption's second pair, `T = {V₁, W₂}` and `Z = {V₂, W₂}`, satisfies the
back-door criterion, and `caption_pair` proves that it also meets (i)
`X ⊥ {V₂, W₂} | {V₁, W₂}` and (ii) `Y ⊥ {V₁, W₂} | X, V₂, W₂`. The caption
says the pair fails the conditions. Replacing `W₂` with `W₁` in `Z`, as
in the text, gives the pair that fails in both roles.
[Figure 1, journal p. 79](https://ftp.cs.ucla.edu/pub/stat_ser/r343w-reprint.pdf#page=5)

## Figure 2 and Section 4

Figure 2 (p. 8) has the arrows `W₁ → W₂`, `W₁ → X`, `W₄ → W₂`, `W₄ → W₃`,
`W₅ → W₃`, `W₅ → Y`, `V₁ → V₂`, `V₁ → X`, `V₂ → Y` and `X → Y`.
`no_admissible_subset` proves that no subset of `{W₁, W₂, W₃}` satisfies the
back-door criterion. `boundaries` computes the Markov boundaries used in the
caption and Section 4: `{W₁}` for `{W₁, W₂}` and `{W₁, W₃}`, `∅` for `{W₃}`
and `{W₄}`, `{W₂}` for `{W₂}`, `{W₁, V₁}` for `{W₁, W₂, V₁}` and `{V₂}` for
`{V₂, W₃}`. `boundary_least` proves that for every subset `S` of
`{W₁, W₂, W₃, W₄, V₁, V₂}` the removal procedure returns a blanket contained
in every blanket of `S`, so on these sets it computes the Markov boundary of
Definition 8. `section_four_pairs` confirms `{W₁, W₂} ∼ {W₁, W₃}` and
`{W₄} ∼ {W₃}` and rejects `{W₁}` versus `{W₂}` and `{W₂}` versus `{W₃}`.
`stepwise_chain` checks the chain
`{W₁, W₂, V₁} ∼ {W₁, V₁} ∼ {V₁} ∼ {V₁, V₂} ∼ {V₂} ∼ {V₂, W₃}`: its outer steps
meet condition 1 and its middle sets satisfy the back-door criterion.
`lemma_three_check` proves Lemma 3 for every pair of subsets of
`{W₁, W₂, W₃, W₄}`. `w1w2_c_equivalent` gives `{W₁, W₂} ∼ {W₁, W₃}` for every
distribution with `Markov` for the figure and `Overlap` for `X` and `W₁`.
[Figure 2 and Section 4](https://ftp.cs.ucla.edu/pub/stat_ser/r343w.pdf#page=8)

For the failed chain toward `Z = {W₃}`, the text says it cannot proceed
"toward `Z_m = {W₃}`". The caption and `boundaries` give `Z_m = ∅`.
`no_step_to_w3` proves that `{V₁}` passes the test with neither `∅` nor
`{W₃}` and that `{W₁, W₂, V₁}` fails it with `{W₃}`, so the text's conclusion
is unaffected. [Figure 2, journal p. 81](https://ftp.cs.ucla.edu/pub/stat_ser/r343w-reprint.pdf#page=7) ·
[Section 4, journal p. 82](https://ftp.cs.ucla.edu/pub/stat_ser/r343w-reprint.pdf#page=8)

## Open

The necessity part of Theorem 2, which rests on a parametrization
argument, is not formalized. Neither is the sufficiency of condition 2,
which rests on Lemma 1 (the back-door criterion implies G-admissibility)
and on causal semantics. Lemma 3, the uniqueness of the minimal blanket
from Appendix A, and the general correctness of the removal procedure are
checked only on Figure 2. The global Markov property behind
`Markov` is an explicit hypothesis. Section 5 is not formalized: the
extended back-door criterion, Lemmas 4–5, Theorem 3 and its conjectured
converse. Theorem 5, the separate partition test for Theorem 4 in Appendix A, and the
polynomial-time claims are also open. The generalized back-door
construction of [Perković et al. (2018)](perkovic-et-al-2018-dag-adjustment.md)
is formalized separately.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | R-343w (October 2013) and journal reprint (2014) | Source comparison of Theorem 1 and Figure 1 in both copies | `gpt-6.3-astra` | `persistent` | The second caption pair repeats W₂ in both sets. The nearby example instead uses W₁ in Z. The discrepancy survives in the reprint. |
