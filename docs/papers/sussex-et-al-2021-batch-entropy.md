# Sussex, Uhler and Krause (2021), batch entropy for causal discovery

<!-- topic: Experimental design -->

[Paper index](../paper-checks.md)

Section 4.2 provides the Separating System Greedy selection rule used by
CGA's `greedy_entropy_intervention_design`. The check uses the exact-outcome
specialization described in the CGA reference. It starts from a fixed list
containing each compatible DAG once, assigns uniform weight to the list,
and uses ideal feedback giving the directed edges crossing each known
target set. Experiments stay separate in the joint outcome key.
The Lean input is an ordered pool of already normalized, size-limited
target sets. The default pool construction is outside this check.
[NeurIPS paper, §4.2](https://proceedings.neurips.cc/paper/2021/file/06d5ae105ea1bea4d800bc96491876e9-Paper.pdf#page=7)

## Counts and greedy choice

[BatchEntropy.lean](../../OpenCausalScience/Papers/SussexEtAl2021/BatchEntropy.lean)
proves that the joint outcome histogram counts the candidates with each
signature and sums to the number of candidates. The directed cut for a
target and its complement is the same (`cut_arrows_complement`).
The [perfect-intervention cut criterion](hauser-buhlmann-2012-interventional-equivalence.md)
explains the graphical representation. The
[He–Geng singleton check](he-geng-2008-active-learning.md) supplies the
enumerator and uses the same key for entropy comparisons.

For positive block counts $n_1,\ldots,n_s$ with common total $N$,
the outcome probabilities are $n_i/N$. Their entropy is

$$
H = \log N - N^{-1}\log\!\left(\prod_i n_i^{n_i}\right).
$$

CGA minimizes this exact integer product at each step. It keeps the first
pool entry in a tie and returns the joint entropy in nats as a floating-point
value. Lean checks `next_target_minimizes_key` and that the first entry wins
when it attains the minimum (`next_target_first_of_minimal`). The equality
with real-log entropy follows from the displayed formula. The Python
floating-point calculation and the statistical estimator are outside this
formalization. The Lean result is a greedy step within the supplied pool.
It leaves the paper's approximation guarantee and pool construction open.

## CGA triangle example

The CGA reference supplies the complete undirected triangle on $A,B,C$
with the pool $(\{A,B\},\{A\},\{C\})$ in that order. It has six compatible
DAGs. With budget two and target size cap two, each first-round option
gives counts $(1,1,2,2)$ and entropy key $16$, so the first target is
$\{A,B\}$. Adding $\{A\}$ reveals the remaining edge, giving six
singleton blocks with key $1$ and entropy $\log 6$. Adding $\{C\}$
gives the complementary cut and preserves the four blocks with key $16$.

The [replay](../../replay/SussexBatchEntropy.lean) gives both rounds'
candidate scores, the selected batch and the exact masses as
[JSON](../../replay/fixtures/sussex-batch-entropy.json).

```sh
lake build OpenCausalScience.Papers.SussexEtAl2021.BatchEntropy
lake env lean -DwarningAsError=true replay/SussexBatchEntropy.lean
```

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | NeurIPS 2021 | Source comparison of §4.2 and the SSG choice | `gpt-6.3-astra` | `persistent` | The exact entropy calculation starts with a supplied pool and uniform list of compatible DAGs. Candidate generation and stochastic observation models are separate. |
