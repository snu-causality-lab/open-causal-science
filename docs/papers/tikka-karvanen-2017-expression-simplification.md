# Tikka and Karvanen (2017), simplifying probabilistic expressions

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

[JMLR 18(36), pp. 1–30](https://jmlr.org/papers/v18/16-166.html) · [Journal PDF](https://www.jmlr.org/papers/volume18/16-166/16-166.pdf) · [Author's R implementation](https://github.com/santikka/causaleffect/blob/master/R/simplify.R)

## Insertion and elimination in Figure 3

Section 5, pp. 14–15, simplifies the effect of `W` on `X` by summing out `Y`. The factor inserted into the sum for each fixed `z` is \(P(w\mid z,y)/P(w\mid z)\). The paper's graph has \(W\perp Y\mid Z\), so the factor is one on the relevant support when the denominator is nonzero. Summing the numerator over `Y` gives \(P(z,w,x)\) and division gives \(P(z)P(x\mid w,z)\).

[Figure3.lean](../../OpenCausalScience/Papers/TikkaKarvanen2017/Figure3.lean) verifies the following.

- `treatment_separated_from_y` checks the separation on the published graph. `treatment_connected_to_z` checks that every conditioning subset of the two other vertices leaves `W` and `Z` connected. `added_edge_connects_treatment_to_y` checks a modified graph with the edge `Y → W`.
- `insert_treatment_factor` and `eliminate_y` prove the equality for arbitrary finite rational tables with explicit support, conditional independence, nonzero denominator, and chain rule identities. At strata with \(P(z)=0\), each \(P(y)P(z\mid y)\) term is assumed zero and Lean proves equality without division. Strata with \(P(z)\ne0\) require \(P(w\mid z)\ne0\).
- `positive_binary_example` computes both expressions as \(1/2\). With `Y → W`, `dependent_treatment_example` keeps the original effect at \(1/2\) while the proposed reduction gives \(3/5\). In both examples, the reduced expression uses an observational conditional calculated from joint weights.

The graph checks and table proofs meet at the stated independence identity. The soundness and completeness of Algorithm 1 with respect to simplification sets (Theorem 7) remain open in this formalization. The rewrite covers one observational distribution, with one fixed treatment value and outcome value at a time.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | JMLR 18(36), 2017 | Source comparison of the publication identifier and the insertion in Figure 3 | `gpt-6.3-astra` | `persistent` | **Corrected.** The journal gives article 36, pp. 1–30. The URL uses manuscript identifier 16-166. The inserted ratio is one on the stated support. |
