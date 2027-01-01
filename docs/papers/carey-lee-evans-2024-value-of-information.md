# Carey, Lee and Evans (2024), value of information in insoluble decision problems

<!-- topic: Causal decision making -->

[Paper index](../paper-checks.md)

> **Verified counterexample** · [Lemma 13](#lemma-13) · At the first differing bit, a prescribed zero table can prevent any extension from realizing the target transcript.
> **Verified discrepancy** · [Definition 16 and Appendix C](#definition-16-and-appendix-c) · The printed size bound alone leaves room for an injective packing of fork tables into complete response signatures.
> **Verified counterexample** · [Lemma 21](#lemma-21) · A copying policy attains the maximum expected utility under the printed condition for nonoptimality.
> **Verified discrepancy** · [Lemma 23, proof in Appendix B.7](#lemma-23) · The middle fork leg can pass through the last control-path parent.
> **Verified counterexample** · [Lemma 26](#lemma-26) · A six-vertex graph meets the stated conditions and has neither permitted information-path endpoint.
> **Verified discrepancy** · [Figure 11 and the policy on p. 21](#figure-11) · The displayed utility reads a nonparent, and the blue payoff depends on the source value under the stated reading.
> **Verified counterexample** · [Supplement Theorem LB-2](#supplement-theorem-lb-2) · The printed independence condition with an empty exogenous tuple permits deletion that lowers the optimum.

These checks use *Toward a Complete Criterion for Value of Information in
Insoluble Decision Problems*, TMLR, December 2024, and its published
supplement. The Lean statements address the individual claims and proof
steps below. Theorem 8 itself is outside their scope.
[Publication](https://openreview.net/forum?id=0RUzRV05Jn) ·
[Article PDF](https://api2.openreview.net/notes/attachment?id=0RUzRV05Jn&name=pdf) ·
[Supplement PDF](https://api2.openreview.net/notes/attachment?id=0RUzRV05Jn&name=supplementary_material)

The statements are in
[Counterexamples.lean](../../OpenCausalScience/Papers/CareyEtAl2024/Counterexamples.lean).
Names below are relative to
`OpenCausalScience.Papers.CareyEtAl2024.Counterexamples`.

## Lemma 13

In `printed_lemma13_counterexample` the two transcripts share the source
bit and disagree at the first lookup, so the printed condition on
earlier lookups is vacuous. The prescribed first table is identically
zero. Every extension preserving that table fails to realize the
transcript whose first lookup is one.
[Article p. 14](https://openreview.net/pdf?id=0RUzRV05Jn#page=14) ·
[Supplement §B.3, p. 26](https://openreview.net/attachment?id=0RUzRV05Jn&name=supplementary_material#page=3)

## Definition 16 and Appendix C

For $b=1,c=2$, `printed_counting_parameters` checks that the printed
choice is $k=4$. A fork table has 16 bits and a complete response
signature contains a six-bit response for each of four assignments.
`printed_bound_allows_injective_signatures` packs the table into those
24 slots injectively. Thus the printed bound alone does not force a
collision in Appendix C's counting argument for Lemma 25.
[Definition 16, p. 15](https://openreview.net/pdf?id=0RUzRV05Jn#page=15) ·
[Counting proof, supplement §C](https://openreview.net/attachment?id=0RUzRV05Jn&name=supplementary_material#page=6)

## Lemma 21

`Lemma21.printed_lemma21_counterexample` uses a uniform payload on the
single channel $A\to X_0\to Y$, with $A\to Y$ supplying the comparison
value. Copying attains the largest possible agreement count, with
probability one. The printed statement predicts that such a policy
fails to attain maximum expected utility, since its agreement
probability is not strictly below one. In this one-channel model,
copying attains that maximum.
[Article p. 18](https://openreview.net/pdf?id=0RUzRV05Jn#page=18)

## Lemma 23

`Lemma23.conditions_ABC` and `Lemma23.available_materiality_paths`
check the graphical conditions and the paths. In
`Lemma23.path_exclusion_fails`, the last control-path parent $P$ is a
descendant of the intersection decision $T$ and lies on the middle
fork leg $U\to P\to W$. This contradicts the exclusion used in §B.7.
The probability equality in Lemma 23 is outside this check.
[Article pp. 18–19](https://openreview.net/pdf?id=0RUzRV05Jn#page=18) ·
[Supplement §B.7, p. 28](https://openreview.net/attachment?id=0RUzRV05Jn&name=supplementary_material#page=5)

## Lemma 26

In `PathExtraction.printed_lemma26_counterexample` the decisions are
$X,D$, the omitted context is $Z$, and the sole retained context is $R$.
The DAG meets conditions A and B and has an empty latent set. Clause III
forces $Z<X<R<D$. Conditioning on the prefix closure $\{X\}$ leaves
$Z\leftarrow Q\to R$ open, violating clause II. With the full closure
$\{X,D,R\}$ neither $R$ nor $Y$ has an active information path from $Z$.
The path test uses Definition 5, including blocking of conditioned
endpoints.
[Article pp. 5, 9 and 20](https://openreview.net/pdf?id=0RUzRV05Jn#page=20) ·
[Supplement §D.1](https://openreview.net/attachment?id=0RUzRV05Jn&name=supplementary_material#page=7)

## Figure 11

The displayed parents of $Y$ are $V,X_0,X_3,A_1,A_2,A_3$.
`Figure11.printed_utility_reads_nonparent` varies $X_2$ with those
parents fixed and changes the utility. Interpreting the proposed
policy's scalar expression for $X_0$ as its first bit,
`Figure11.printed_policy_blue_term` gives blue payoffs one and zero
for the two source values.
[Policy, p. 21](https://openreview.net/pdf?id=0RUzRV05Jn#page=21) ·
[Figure and utility, p. 22](https://openreview.net/pdf?id=0RUzRV05Jn#page=22)

## Supplement Theorem LB-2

The witness satisfies the LB-1 tuple and checks nonredundancy using
the cited test that deletes the action vertex.
`WeakLB2.independent_of_empty_tuple` and `WeakLB2.weak_fixpoint_accepts`
check the printed independence and fixpoint steps with an empty
exogenous tuple. `WeakLB2.printed_lb2_score_gap` proves that the best
deterministic policies score $12$ with the original context and $8$
after deletion. Averaging over four equiprobable worlds gives maximum
expected utilities of $3$ and $2$, respectively. The same empty
dependency set fails the exact conditional-kernel equality in the
cited result, as checked by `WeakLB2.no_empty_exact_kernel`.
[Supplement §A, p. 24](https://openreview.net/attachment?id=0RUzRV05Jn&name=supplementary_material#page=1) ·
[Lee and Bareinboim (2020), Theorem 1](https://proceedings.neurips.cc/paper_files/paper/2020/file/61a10e6abb1149ad9d08f303267f9bc4-Paper.pdf#page=5) · [Theorem 2](https://proceedings.neurips.cc/paper_files/paper/2020/file/61a10e6abb1149ad9d08f303267f9bc4-Paper.pdf#page=7)

## Reproduce the Lean checks

From the OCS root with the pinned Lean 4.36.0 toolchain, run

```sh
lake build
lake env lean -DwarningAsError=true OpenCausalScience/Axioms.lean
```

The article PDF has SHA-256
`86767e137c23fc8994c4c6e9fbb8b37b31fb223637f3a747da69e82f15478aa2`.
The supplement has SHA-256
`00091a106164b85e086e2706b23a0b5790a4934e42c73155b35b2a09c30085f6`.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | TMLR, December 2024 and supplement | Source comparison of Lemmas 13, 21, 23, 26, Definition 16, Figure 11 and LB-2 | `gpt-6.3-astra` | `persistent` | The cited premises and the supplementary independence condition occur in the specified texts. The local objections do not establish a counterexample to Theorem 8. |
