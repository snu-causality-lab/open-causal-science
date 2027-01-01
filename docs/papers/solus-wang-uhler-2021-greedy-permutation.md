# Solus, Wang and Uhler (2021), greedy permutation-based causal inference

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)

The Lean companion checks the four-vertex oracle from Appendix B.5 of arXiv v4. Its three independences are $1\perp 2\mid\{4\}$, $1\perp 3\mid\{2\}$ and $2\perp 4\mid\{1,3\}$, with their symmetric versions. A probability law realizing the oracle and the general consistency and associahedron results are separate statements. [Biometrika article](https://doi.org/10.1093/biomet/asaa104) · [arXiv v4, p. 27](https://arxiv.org/pdf/1702.03530v4#page=27)

From order `1423`, covered reversals followed by linear extensions stay within three five-arrow DAGs. Among all 24 orders, the minimum has four arrows. The minimizers share their skeleton and unshielded colliders. Every order with more than four arrows admits a path to fewer arrows within five adjacent swaps, with the arrow count unchanged until the last swap. A move can use any order representing the current DAG. Choosing the representative takes no swap. The check reuses the [GRaSP search](lam-et-al-2022-grasp.md). [Figure10.lean](../../OpenCausalScience/Papers/SolusEtAl2021/Figure10.lean)

### Figure 10(d) in arXiv v4

After reversing $4\to2$ in Figure 10(c), order `2413` produces the five-arrow DAG. The printed order `2143` gives six arrows under the same oracle. Panel (d) also draws $1\to2$, which closes the directed cycle $1\to2\to4\to1$. The covered reversal gives the five-arrow graph obtained by omitting $1\to2$ from that panel. The order calculation is checked in Lean. The extra arrow and the use of $\mathcal{C}$ for the oracle $\mathcal{D}$ in the same paragraph are observations from the arXiv page. [Figure 10 and surrounding text](https://arxiv.org/pdf/1702.03530v4#page=27)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | Biometrika 108 (2021), arXiv 1702.03530v4 | Source comparison of Appendix B.5 and Figure 10 | `gpt-6.3-astra` | `persistent` | Page 27 lists the three independences of D and the starting order 1423. The oracle calculation makes no distributional realization claim. |
