# Hyttinen, Eberhardt and Hoyer (2013), experiment selection for causal discovery

<!-- topic: Experimental design -->

[Paper index](../paper-checks.md)

An experiment $E_k = (J_k, U_k)$ intervenes on the variables in $J_k$ and passively observes $U_k = V \setminus J_k$. A family of experiments satisfies the unordered pair condition for $\{x_i, x_j\}$ when some experiment intervenes on one of the two variables and observes the other. It satisfies the ordered pair condition for $(x_i, x_j)$ when some experiment intervenes on $x_i$ and observes $x_j$. Section 4 finds the least number of experiments that satisfy either condition for all pairs of $n$ variables. This record follows the article in JMLR 14 (2013), pp. 3041–3071. [Definitions 1 and 2, pp. 3044–3045](https://www.jmlr.org/papers/volume14/hyttinen13a/hyttinen13a.pdf#page=4)

## Index sets

[SeparatingSystem.lean](../../OpenCausalScience/Discovery/SeparatingSystem.lean) represents $K$ experiments on $n$ variables by `J : Fin K → Fin n → Bool`, where `J k i` says whether experiment $k$ intervenes on variable $i$. The index set of variable $i$ lists the experiments that intervene on it. `SeparatingSystem J` and `CompletelySeparatingSystem J` require the unordered and the ordered pair condition for all distinct pairs, as in Definitions 4 and 5. `separatingSystem_iff_indexSets_distinct` proves Lemma 8: the unordered condition holds for all pairs exactly when the index sets are distinct. `completelySeparatingSystem_iff_indexSets_antichain` proves Lemma 10: the ordered condition holds for all ordered pairs exactly when no index set is contained in another. [Lemma 8, p. 3049](https://www.jmlr.org/papers/volume14/hyttinen13a/hyttinen13a.pdf#page=9) · [Lemma 10, p. 3050](https://www.jmlr.org/papers/volume14/hyttinen13a/hyttinen13a.pdf#page=10)

## Eq. (1): the unordered pair condition

`ceilLog2 n` is the least $K$ with $n \le 2^K$. `exists_separatingSystem_iff` proves that $K$ experiments can satisfy the unordered condition for all pairs of $n$ variables exactly when `ceilLog2 n ≤ K`. This is Eq. (1), $c(n) = \lceil \log_2 n \rceil$. The Lean statement includes $n = 0$ and $n = 1$, where no experiment is needed. The construction gives the variables distinct binary numerals, the method the paper attributes to Rényi (1961) (`binaryDesign_separatingSystem`). The lower bound counts the $2^K$ possible index sets (`le_two_pow_of_separatingSystem`). [Eq. (1), p. 3050](https://www.jmlr.org/papers/volume14/hyttinen13a/hyttinen13a.pdf#page=10)

## Eq. (2): the ordered pair condition

Distinct index sets of a common size are never nested. `constantWeightDesign_completelySeparating` assigns $n$ distinct $r$-subsets of the $K$ experiments whenever $n \le \binom{K}{r}$. `orderedMinimum n` is the least $K$ with $n \le \binom{K}{\lfloor K/2 \rfloor}$, and `exists_completelySeparatingSystem_of_orderedMinimum_le` constructs a completely separating system with that many experiments. `ceilLog2_le_orderedMinimum` shows that the ordered condition never needs fewer experiments than the unordered one.

The matching lower bound uses Sperner's theorem, Theorem 11. The Mathlib module [HyttinenSperner.lean](../../analysis/OpenCausalScienceAnalysis/Discovery/HyttinenSperner.lean) applies `IsAntichain.sperner` to the index sets of Lemma 10. `exists_completelySeparatingSystem_iff_orderedMinimum_le` proves that $K$ experiments can satisfy the ordered condition for all ordered pairs exactly when `orderedMinimum n ≤ K`. `orderedMinimum_eq_find` identifies `orderedMinimum n` with $\min\{K : \binom{K}{\lfloor K/2 \rfloor} \ge n\}$, the form printed in Eq. (2). [Theorem 11 and Eq. (2), p. 3052](https://www.jmlr.org/papers/volume14/hyttinen13a/hyttinen13a.pdf#page=12)

## Figures and counts

[MinimalExperiments.lean](../../OpenCausalScience/Papers/HyttinenEtAl2013/MinimalExperiments.lean) checks the displayed designs. `figure2_designs` shows that the interventions on $x$ and on $y$ satisfy the unordered but not the ordered condition for three variables, and that three single or three double interventions satisfy the ordered condition. `figure3_eq_binaryDesign` identifies the three experiments of Figure 3 with the binary design on seven variables, and `nine_variables_exceed_three_experiments` confirms the caption's remark that nine variables need four experiments. `figure6_eq_constantWeightDesign` identifies the four experiments of Figure 6 with the six 2-subsets of $\{1, 2, 3, 4\}$ in the printed order. Evaluation gives the counts 2 and 3 for three variables and 7 and 9 for 100 variables, as stated in the text and in the Figure 4 caption. At 5000 variables, the right end of Figure 4, the counts are 13 and 15. [Figure 3, p. 3049](https://www.jmlr.org/papers/volume14/hyttinen13a/hyttinen13a.pdf#page=9) · [Figure 4, p. 3051](https://www.jmlr.org/papers/volume14/hyttinen13a/hyttinen13a.pdf#page=11) · [Figure 6, p. 3052](https://www.jmlr.org/papers/volume14/hyttinen13a/hyttinen13a.pdf#page=12)

The text after Eq. (2) says that the two counts differ by "only 2 or 3 experiments" over the range of Figure 4. `three_variable_counts` and `seventy_variable_counts` give a difference of one experiment at $n = 3$, the paper's own example, and at $n = 70$, where $\binom{8}{4} = 70$. The remark therefore does not hold for every model size in the figure. [p. 3053](https://www.jmlr.org/papers/volume14/hyttinen13a/hyttinen13a.pdf#page=13)

## Pair conditions and identifiability

The results above treat the pair conditions as combinatorial properties of the intervention sets. The paper links them to identifiability through cited theorems. Under causal sufficiency, acyclicity and faithfulness, a family of experiments identifies a causal Bayes network exactly when every pair satisfies the ordered condition in both directions, or the unordered condition together with the covariance condition (Eberhardt 2007). For linear structural equation models, without those three assumptions, the ordered condition for all ordered pairs is necessary and sufficient. These statistical identifiability results are not formalized here. For perfect interventions on DAGs, the [Hauser and Bühlmann (2014) record](hauser-buhlmann-2014-active-learning.md) proves a graph-level counterpart: with the observational regime included, added targets identify every DAG on $n$ vertices exactly when they form a separating system. [Identifiability results, pp. 3045–3046](https://www.jmlr.org/papers/volume14/hyttinen13a/hyttinen13a.pdf#page=5)

## What remains open

Lean does not check the Stirling approximation of $c(n)$ after Eq. (2), the bounds and constructions for limited intervention set sizes in Section 5, or the use of background knowledge in Section 6. The lower bound in Eq. (2) is proved in the analysis package, which depends on Mathlib, and not in the Std library.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | JMLR 14 (2013) | Source comparison of Eqs. (1)–(2), Lemmas 8 and 10 and Theorem 11 | `gpt-6.3-astra` | `persistent` | Distinct incidence rows suffice for unordered separation. Ordered separation requires incomparable rows. |
