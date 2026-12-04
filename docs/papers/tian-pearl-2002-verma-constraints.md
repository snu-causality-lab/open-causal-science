# Tian and Pearl (2002), equality constraints on observed distributions

<!-- topic: Graphical Markov models -->

[Paper index](../paper-checks.md)

## Figure 1(a) and Equation (1)

The graph has observed variables along (A 	o B 	o C 	o D) with a
hidden common cause of (B) and (D). Equation (1) states that
(sum_b P(dmid a,b,c)P(bmid a)) is invariant to (a).
[UAI 2002, Figure 1(a) and Eq. (1)](https://ftp.cs.ucla.edu/pub/stat_ser/r305.pdf)

[VermaConstraint.lean](../../OpenCausalScience/Papers/TianPearl2002/VermaConstraint.lean)
proves the equality for arbitrary finite factors of this graph on
the specified observational support. Summing the joint factorization
over the hidden variable and canceling the supported normalizer
rewrites the expression as (sum_u P(u)P(dmid c,u)). The proof uses
normalization of the kernel for (B) given (A,U).

The recursive generation of equality constraints in §4.2 and the
district calculations of Figure 3 remain open here. The
[Tian–Pearl Q decomposition](tian-pearl-2003-q-decomposition.md)
gives the factorization used by those calculations.
