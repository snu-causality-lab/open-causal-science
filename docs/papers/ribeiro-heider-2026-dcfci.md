# Ribeiro and Heider (2026), dcFCI compatibility scores

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)

The journal article appears in *IEEE Transactions on Pattern Analysis and
Machine Intelligence* 48(10), pp. 12056–12067. The definition and example
numbers here follow the accepted manuscript bearing the journal DOI.
The earlier arXiv v1 displays some scores at different decimal values.
[Journal record](https://doi.org/10.1109/TPAMI.2026.3694088) · [Accepted manuscript, §§ IV–V](https://www.researchgate.net/publication/404992781_dcFCI_Robust_Causal_Discovery_Under_Latent_Confounding_Unfaithfulness_and_Mixed_Data/fulltext/6a70cd7788c14164ad2bc78f/dcFCI-Robust-Causal-Discovery-Under-Latent-Confounding-Unfaithfulness-and-Mixed-Data.pdf#page=5) · [arXiv v1, § V](https://arxiv.org/html/2505.06542v1#S5)

## Conjunction bounds and candidate comparison

Definition 2 scores the conjunction of the conditional independence and
dependence hypotheses selected by a PAG. For a finite list with posterior
marginals $p_i$, the lower bound is $\max(0,1-\sum_i(1-p_i))$, equivalent
to $\max(0,\sum_i p_i-(T-1))$ for $T$ hypotheses. The upper bound is the
smallest $p_i$ for a nonempty list. A predicted dependence uses
$1-p_i$ when $p_i$ denotes the probability of the independence hypothesis.
[Accepted manuscript, Definition 2](https://www.researchgate.net/publication/404992781_dcFCI_Robust_Causal_Discovery_Under_Latent_Confounding_Unfaithfulness_and_Mixed_Data/fulltext/6a70cd7788c14164ad2bc78f/dcFCI-Robust-Causal-Discovery-Under-Latent-Confounding-Unfaithfulness-and-Mixed-Data.pdf#page=5)

[CompatibilityScore.lean](../../OpenCausalScience/Papers/RibeiroHeider2026/CompatibilityScore.lean)
proves `frechet_bounds_conjunction` for any normalized finite rational
law on hypothesis truth values, allowing dependence among hypotheses.
Equation (7) conditions on the conjunction of hypotheses common to the
candidates. `condition_on_certain_common` verifies its simplification
when that conjunction has posterior mass one. With uncertain common
hypotheses, the comparison still requires conditional marginal
probabilities or other joint information.
[Accepted manuscript, Equation (7) and Theorem 2](https://www.researchgate.net/publication/404992781_dcFCI_Robust_Causal_Discovery_Under_Latent_Confounding_Unfaithfulness_and_Mixed_Data/fulltext/6a70cd7788c14164ad2bc78f/dcFCI-Robust-Causal-Discovery-Under-Latent-Confounding-Unfaithfulness-and-Mixed-Data.pdf#page=7)

The authors' R implementation calls `getProbConjunction` on probabilities
of the disputed predictions, and stores the tuple lower bound,
$1-\operatorname{mean}((1-p_i)^2)$, upper bound. The lower and upper labels
in the adjacent code comments are reversed. For a valid candidate with
no disagreements the comparison function explicitly returns $(1,1,1)$.
The standalone helper instead returns $(1,+\infty)$ on an empty list.
`comparisonScore` implements the comparison tuple and checks its empty
case. The fixture compares the seven nonempty tuples with the R
conjunction and squared-distance helpers at revision `a27c495`.
[R conjunction helper](https://github.com/adele/dcFCI/blob/a27c495acc28810a1e8e95878d535d90f82faaaf/R/score_utils.R#L148-L161) · [R candidate comparison](https://github.com/adele/dcFCI/blob/a27c495acc28810a1e8e95878d535d90f82faaaf/R/score_utils.R#L355-L421)

## Figure 1 straightforward score

`figure_one_straightforward` computes m-separation on the marked
graph in Figure 1(a), with $X\to A$, $A\to Y$, $B\to Y$ and
$A\leftrightarrow B$. Of all 24 pairwise queries in Table VIII,
only $B\perp X$ and $X\perp Y\mid A,B$ are graphically implied.
Lean applies Definition 2 to the 24 displayed posteriors from arXiv
v1 and obtains $[0,0.612]$. An independent latent-DAG moralization
calculation agrees on every query. The accepted manuscript also reports
$[0,0.612]$ for Figure 2(h)'s MEC-targeted score in Equation (3), which
is computed from the essential hypotheses for that candidate.
[Appendix H, Example 2 and Table VIII](https://arxiv.org/html/2505.06542v1#A8) · [Accepted manuscript, Example 1](https://www.researchgate.net/publication/404992781_dcFCI_Robust_Causal_Discovery_Under_Latent_Confounding_Unfaithfulness_and_Mixed_Data/fulltext/6a70cd7788c14164ad2bc78f/dcFCI-Robust-Causal-Discovery-Under-Latent-Confounding-Unfaithfulness-and-Mixed-Data.pdf#page=8)

## Figure 2 comparison scores

Example 1 gives two order-zero choices with point bounds $0.329$ and
$0.671$. At order one the printed posteriors for independence are $0.388$
for $X\perp Y\mid A$ and $0.198$ for $A\perp Y\mid X$. With these exact
decimal inputs, Lean obtains $[0.414,0.612]$, $[0.190,0.388]$ and
$[0,0.198]$ for (c), (d) and (e). The accepted manuscript prints a lower
bound of $0.413$ for (c). The difference is consistent with rounding
the displayed hypothesis probabilities and bound separately. Candidate
(f) is discarded in the example before scoring. At order two the point
bounds are $0.317$ and $0.683$. Ranking by the upper bound as in the
CGA score comparison gives (b) above (a), (c) above (d) above (e),
and (h) above (g). The authors' R search aggregates scores across rounds
by multiplication. With the default `combine_mse = TRUE`, it sorts
first by the products of aggregated bounds and aggregated `1−MSE`
scores.
[Accepted manuscript, Example 1 and Figure 2](https://www.researchgate.net/publication/404992781_dcFCI_Robust_Causal_Discovery_Under_Latent_Confounding_Unfaithfulness_and_Mixed_Data/fulltext/6a70cd7788c14164ad2bc78f/dcFCI-Robust-Causal-Discovery-Under-Latent-Confounding-Unfaithfulness-and-Mixed-Data.pdf#page=8) · [R default](https://github.com/adele/dcFCI/blob/a27c495acc28810a1e8e95878d535d90f82faaaf/R/dcFCI.R#L835-L847) · [R ranking](https://github.com/adele/dcFCI/blob/a27c495acc28810a1e8e95878d535d90f82faaaf/R/dcFCI.R#L914-L968)

The [Lean replay](../../replay/DcFciCompatibility.lean) emits exact
fractions for the [candidate-score fixture](../../replay/fixtures/dcfci-compatibility.json).
The replay computes the Figure 1 predictions on the marked graph and
takes the Figure 2 predictions and posterior inputs from the example.
Estimating posteriors from data, identifying the comparison relations,
the candidate search, and Theorems 1–3 remain outside these checks. In particular, the official separator routine temporarily removes
the tested edge, asks for bounded possibly m-connecting paths, and tries
the first unused noncollider on each eligible path. The score replay
uses no separator-search completeness premise.
[R separator routine](https://github.com/adele/dcFCI/blob/a27c495acc28810a1e8e95878d535d90f82faaaf/R/dcFCI.R#L82-L149)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | TPAMI 48(10), accepted manuscript, arXiv 2505.06542v1 and code a27c495 | Source comparison of Definition 2, Example 1, Figure 2 and R score functions | `gpt-6.3-astra` | `persistent` | The accepted text prints 0.413. Its displayed inputs 0.388 and 0.198 imply 0.414 when taken as exact decimals. The comparison handles an empty list separately. |
