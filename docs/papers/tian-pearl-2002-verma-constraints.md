# Tian and Pearl (2002), equality constraints on observed distributions

<!-- topic: Graphical Markov models -->

[Paper index](../paper-checks.md)

## Figure 1(a) and Equation (1)

The graph has observed variables along $A \to B \to C \to D$ with a
hidden common cause of $B$ and $D$. Equation (1) states that
$\sum_b P(d\mid a,b,c)P(b\mid a)$ is invariant to $a$.
[UAI 2002, Figure 1(a) and Eq. (1)](https://ftp.cs.ucla.edu/pub/stat_ser/r305.pdf)

[VermaConstraint.lean](../../OpenCausalScience/Papers/TianPearl2002/VermaConstraint.lean)
proves the equality for arbitrary finite factors of this graph on
the specified observational support. Summing the joint factorization
over the hidden variable and canceling the supported normalizer
rewrites the expression as $\sum_u P(u)P(d\mid c,u)$. The proof uses
normalization of the kernel for $B$ given $A,U$.

The recursive generation of equality constraints in §4.2 remains open here. The
[Tian–Pearl Q decomposition](tian-pearl-2003-q-decomposition.md)
gives the factorization used by those calculations.

## Figure 3 and the district factor of V₄

[Figure3.lean](../../OpenCausalScience/Papers/TianPearl2002/Figure3.lean)
starts with the finite two-hidden-source factors of Figure 3.
`prefix_product` proves the local prefix-ratio identity that removes
the factor for V₂. `marginalized_district_eq_product` sums out V₁
using normalization and factors the result into V₃ and V₄ terms.
`extracted_fourth_factor` cancels the supported V₃ term. The result
depends only on V₄ and its parent V₃, so it is invariant to V₂.
Correctness of the full recursive constraint generator in §4.2
remains open.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | UAI 2002, UCLA R-305 | Source comparison of Figure 1(a), Eq. (1) and the district example | `gpt-6.3-astra` | `persistent` | The first panel shows the hidden common cause of B and D. The weighted sum over B removes dependence on A. |
