# Sharifian, Salehkaleybar and Kiyavash (2025), matching-based intervention design

<!-- topic: Experimental design -->

[Paper index](../paper-checks.md)

> **Verified discrepancy** · [§4.2, bipartite edge rule](#matching-support) · The printed entry test uses $W_{\mathrm{ICA}}$. The nonzero-diagonal requirement and Appendix A.4 use $I-W_{\mathrm{ICA}}$.

*Near-Optimal Experiment Design in Linear non-Gaussian Cyclic
Models* represents row-permutation candidates as perfect matchings
and uses experiments to reveal entries of the true assignment.
[NeurIPS proceedings](https://proceedings.neurips.cc/paper_files/paper/2025/hash/5c1188ceaf1c61646a549062b1279729-Abstract-Conference.html)

## Matching support

Section 4.2 starts from $I-W_{\mathrm{ICA}}$ and requires a row
permutation to preserve a nonzero diagonal. Appendix A.4 and Figure 3(a)
use nonzero entries of that matrix for the bipartite edges. The edge
tests printed in §4.2 and Appendix B.2 instead display $W_{\mathrm{ICA}}$.
The Lean model follows the construction in A.4, taking a supplied Boolean
support indexed by column and row. [§4.2](https://proceedings.neurips.cc/paper_files/paper/2025/file/5c1188ceaf1c61646a549062b1279729-Paper-Conference.pdf#page=5) ·
[Supplement, p. 17](https://proceedings.neurips.cc/paper_files/paper/2025/file/5c1188ceaf1c61646a549062b1279729-Supplemental-Conference.zip)

## Exact row feedback

Each entry in a nonempty candidate list has equal mass. An intervention
at one column reveals its row. An outcome with count $n_i$ retains
$n_i$ candidates and has probability $p_i=n_i/N$. Equation (8) gives
$\sum_i p_i(N-n_i)=N\sum_i p_i(1-p_i)$.
[§7, Eq. (8)](https://proceedings.neurips.cc/paper_files/paper/2025/file/5c1188ceaf1c61646a549062b1279729-Paper-Conference.pdf#page=8)

[MatchingInterventions.lean](../../OpenCausalScience/Papers/SharifianEtAl2025/MatchingInterventions.lean)
proves membership in the permutation filter (`mem_support_matchings_iff`)
and the exact-row filter (`mem_observe_iff`). The row counts sum to the
candidate list length (`support_matching_outcome_counts_sum`), counting
any repetitions with their multiplicity. The theorem
`expected_eliminations_eq_probability_sum` proves the rational identity
for $N>0$. The model takes the ICA support and row feedback as inputs.
ICA recovery and intervention identification in Proposition 5.1, the
adaptive guarantee, and the sampling error bound are outside this scope.

## Finite checks

With columns $A,B,C$ in that order and rows numbered $0,1,2$, the diagonal
and cycle entries $(A,2),(B,0),(C,1)$ give exactly the matching vectors
`[0,1,2]` and `[2,0,1]`. At $A$, row counts are `[1,0,1]` and the expected
number eliminated is one. Revealing row 2 retains only `[2,0,1]`
(`diagonal_and_cycle_intervention`). Diagonal-only support on two rows
gives one matching and zero expected eliminations
(`diagonal_only_intervention`). For $W_{\mathrm{ICA}}=0$, this is the
support of $I-W_{\mathrm{ICA}}$. The printed $W_{\mathrm{ICA}}$ test
gives empty support and the same fixture checks that it has no matching.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | NeurIPS 2025 and supplement | Source comparison of §4.2, Figure 3(a), Appendix A.4 and Eq. (8) | `gpt-6.3-astra` | `persistent` | The edge test on p. 5 prints W_ICA. The matching example marks nonzero entries of I − W_ICA. The model uses the example's support. |
