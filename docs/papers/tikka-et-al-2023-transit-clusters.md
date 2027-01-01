# Tikka et al. (2023), Clustering and structural robustness

<!-- topic: Graph operations -->

[Paper index](../paper-checks.md)

*Clustering and Structural Robustness in Causal Diagrams*, *Journal of
Machine Learning Research* 24(195), 1–32. [Published version](https://www.jmlr.org/papers/v24/21-1322.html) ·
[PDF](https://www.jmlr.org/papers/volume24/21-1322/21-1322.pdf) ·
[Author code](https://github.com/santikka/transit_cluster).
The published PDF has SHA-256
`645e5a6cafea00130b0eca86ccab387c0e662c2422956a31964424600b632491`.

> **Verified discrepancy** · [Original Definition 29](#definition-29-and-standard-districts) · The printed path condition is broader than the standard district criterion and admits a counterexample to Theorem 32.

> **Verified counterexample** · [Theorem 32 with standard districts](#theorem-32-with-standard-districts) · The congested condition can hold under standard districts even when contraction loses identifiability.

## Definition 29 and standard districts

In the DAG with a latent root $U\to X,Z$ and an observed parent
$Y\to X,Z$, the printed path condition groups $X,Y,Z$. For example,
$Y\to Z\leftarrow U\to X$ has a collider at its interior observed
vertex, and the printed condition exempts $Y$ at the endpoint.
The standard districts are $\{X,Z\}$ and $\{Y\}$.
Use bidirected connected components of the observed latent projection
in Definition 29. [Published Definition 29](https://www.jmlr.org/papers/volume24/21-1322/21-1322.pdf#page=12) ·
[Shpitser and Pearl, Definition 3](https://cdn.aaai.org/AAAI/2006/AAAI06-191.pdf) ·
[Lean check](../../OpenCausalScience/Papers/TikkaEtAl2023/CComponentDefinition.lean)

### Theorem 32 with printed Definition 29

Extend Fig. 4(a) by an observed sink $q$, with $e\to q$ and a new
latent root $u_3\to r,q$. The cluster $\{r,e\}$ is congested under
the printed condition and loses identifiability of $p(a\mid do(b))$
on contraction. Its members $r,e$ are in different standard
districts. Lean checks the printed paths, contraction, and a pair of
models with matching positive observational laws and distinct
interventional probabilities.
[Lean counterexample](../../OpenCausalScience/Papers/TikkaEtAl2023/Theorem32Printed.lean)

## Theorem 32 with standard districts

In a separate extension of Fig. 4(a), add an observed sink $s$ and
latent roots $u_3\to r,s$ and $u_4\to e,s$. The transit cluster
$\{r,e,s,u_3,u_4\}$ has sole receiver $r$ and observed emitter $e$.
Its observed members form one district within the cluster via
$r\leftrightarrow s\leftrightarrow e$.

Marginalizing $s$ gives Fig. 4(a)'s observed graph. Under positivity,
do-calculus Rules 3 and 2 and adjustment by $r$ give the same
identifying formula in both examples.
$$
p_b(a)=p_{b,e}(a)=p_e(a\mid b)
=\frac{\sum_r p(r)p(a,b\mid e,r)}{\sum_r p(r)p(b\mid e,r)}.
$$
After contraction the second graph has $t\to b\to a$ and
$t\leftrightarrow b,t\leftrightarrow a$. For each of the 32 assignments
to $(t,b,a)$, the two quotient models give the same positive mass.
They give $1/2$ and $1/4$ for $P(A=1\mid do(B=0))$, refuting Theorem 32's
congested case under the corrected definition. Lean checks the graph
conditions, the do-calculus premises, and the countermodel probabilities.
[Do-calculus](https://doi.org/10.1093/biomet/82.4.669) ·
[Lean counterexample](../../OpenCausalScience/Papers/TikkaEtAl2023/Theorem32Standard.lean)

The proof on p. 29 would expand $t\to b\to a$ to $r\to e\to b\to a$.
Maintaining the bidirected connection between $r$ and $e$ requires
$s$, which has no directed path to the hedge root $a$. District membership is
insufficient for this lift.
[Original proof, pp. 28–29](https://www.jmlr.org/papers/volume24/21-1322/21-1322.pdf#page=28)

With a full observational source and the query outside the cluster,
plainness or an observed vertex that is both a receiver and emitter
suffices. [Tabell, Tikka and Karvanen (2026), Theorems 17–18](https://www.jmlr.org/papers/volume27/25-1140/25-1140.pdf#page=14) · [Theorem 19](https://www.jmlr.org/papers/volume27/25-1140/25-1140.pdf#page=15)

## Contraction and acyclicity

Lean checks Definition 4, the boundary edges in Corollary 5, and
acyclicity in Lemma 6. The Figure 4(a) check verifies that
$\{r,e\}$ is a transit cluster with a latent external parent of its
receiver. [Contraction and acyclicity](../../OpenCausalScience/Papers/TikkaEtAl2023/TransitClusters.lean) ·
[Figure 4(a)](../../OpenCausalScience/Papers/TikkaEtAl2023/Figure4A.lean)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | JMLR 24(195), 2023 | Source comparison of Definition 29, Theorem 32 and the standard district interpretation | `gpt-6.3-astra` | `persistent` | **Corrected.** The printed path can contain a hidden vertex without satisfying the usual district test. Substitution of the usual test leaves the separate contraction example. The comparison starts with Theorems 17–18 on PDF p. 14. |
