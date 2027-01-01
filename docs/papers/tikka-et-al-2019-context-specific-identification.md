# Tikka, Hyttinen and Karvanen (2019), context-specific identification

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

## The two labels in Figure 1

The graph has an observed root $A$ and a latent root $L$. The treatment
$X$ has parents $A,L$, and the outcome $Y$ has parents $A,L,X$. The
two labels remove $L\to X$ at $A=0$ and $X\to Y$ at $A=1$. Equation (1)
uses these labels to recover the effect from $P(Y\mid X,A=0)$,
$P(Y\mid A=1)$, and the marginal of $A$.
[NeurIPS 2019 proceedings, Figure 1, §2 and Eq. (1)](https://proceedings.neurips.cc/paper_files/paper/2019/file/d88518acbcc3d08d1f18da62f9bb26ec-Paper.pdf)

[ContextIdentification.lean](../../OpenCausalScience/Papers/TikkaEtAl2019/ContextIdentification.lean)
proves `figure1_identification` for rational kernels on finite state lists.
It models the labels as equalities of local kernels, uses independent root
weights, and requires support for the treatment cell at $A=0$. Apart from
the binary root $A$, the state spaces are arbitrary. It reuses
[FiniteContextMixture.lean](../../OpenCausalScience/Identification/FiniteContextMixture.lean)
for intervention, marginalization, and the conditional calculation in the
stratum where $X$ ignores $L$.

`UnlabelledExample.same_observed_different_effect` gives two positive
binary models on the underlying DAG with the same $P(A,X,Y)$ and different
$P(Y=1\mid\mathrm{do}(X=1))$, respectively $1/2$ and $33/64$. Separate
Lean declarations check normalization and positivity for every local
treatment and outcome row.

The checked formula and witness concern Figure 1. Theorem 1's hardness
reduction, the general CSI calculus, and the search procedure are outside
this companion's proof scope.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | NeurIPS 2019 | Source comparison of Figure 1, §2 and Eq. (1) in §4.2 | `gpt-6.3-astra` | `persistent` | The two labels use opposite levels of A. The second term of the formula averages over the factual treatment. |
