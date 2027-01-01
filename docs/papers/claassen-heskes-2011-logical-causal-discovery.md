# Claassen and Heskes (2011), minimal independencies and causal relations

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)

Claassen and Heskes infer causal relations from minimal conditional (in)dependencies. Lemma 2 gives two rules for a DAG with observed, latent and selection variables. Section 2.1 defines minimality, and Section 3 treats `X`, `Y` and `Z` as disjoint observed variables or sets and `S` as the possibly empty set of selection nodes. [Section 2.1, p. 2](https://arxiv.org/pdf/1202.3711#page=2) · [Lemma 2 and Example 1, p. 4](https://arxiv.org/pdf/1202.3711#page=4) · [Appendix A, p. 8](https://arxiv.org/pdf/1202.3711#page=8)

## Lemma 2

In the source, $X \perp Y \mid W \cup [Z]$ states that $X$ and $Y$ are independent given $W \cup Z$ and dependent given $W \cup Z'$ for every proper subset $Z' \subsetneq Z$. The printed definition displays the clause on proper subsets, and the brackets mark the minimal part of the observed independence. Minimal dependence $X \not\perp Y \mid W \cup [Z]$ is the dual statement. $Z \Rightarrow T$ means a directed path from $Z$ to a vertex of $T$, which is irreflexive by Proposition 1. For a single node $Z$, Lemma 2 states

1. $X \perp Y \mid W \cup [Z] \vdash Z \Rightarrow (X \cup Y \cup W \cup S)$,
2. $X \not\perp Y \mid W \cup [Z] \vdash Z \not\Rightarrow (X \cup Y \cup W \cup S)$,

with the special case $X \perp Y \mid [W \cup Z] \vdash Z \Rightarrow (X \cup Y \cup S)$.

[MinimalIndependence.lean](../../OpenCausalScience/Papers/ClaassenHeskes2011/MinimalIndependence.lean) proves these rules for d-separation in arbitrary finite DAGs. `SelectedIndependent G S X Y W` expresses d-separation of `X` and `Y` by $W \cup S$ using `Chickering2002.GraphCI`. Under the paper's Markov and faithfulness assumptions this corresponds to an observed independence. Paths range over the full DAG, including latent vertices and observed vertices absent from the query.

| Declaration | Statement |
| --- | --- |
| `minimal_independence_single_iff`, `minimal_dependence_single_iff` | For a single node `z`, minimality states that adding `z` to `W` changes the statement. |
| `causes_of_minimal_independence` | Rule 1. |
| `not_causes_of_minimal_dependence` | Rule 2. |
| `causes_of_minimal_independence_set` | Rule 1 for each node `z` of a set `Z`: $z \Rightarrow (X \cup Y \cup W \cup S)$. |
| `not_causes_of_minimal_dependence_set` | Rule 2 for each node `z` of a set `Z`: $z \not\Rightarrow (X \cup Y \cup W \cup Z \cup S)$. |
| `causes_of_minimal_separating_set` | The special case: each node of a minimal separating set `M` with $X \perp Y \mid [M]$ satisfies $z \Rightarrow (X \cup Y \cup S)$. |
| `causes_right_of_minimal_pair` | Example 1: $X \perp Y \mid [M]$ and $X \not\perp U \mid W \cup [z]$ for some $z \in M$ give $z \Rightarrow Y$. |

The single-node rules require `X` and `Y` to be disjoint from $W \cup S$ and `z` to lie outside `X` and `Y`. Minimality puts `z` outside $W \cup S$. The set versions require `X` and `Y` to be disjoint from $W \cup Z \cup S$. Lean allows `X` and `Y` to overlap. For Rule 1 with a set `Z`, the proof removes the other nodes of `Z` from the ancestry target by induction on the rank of `z`. The single-node proofs use ancestral moralization, `Moralization.Query.dConnection_iff_moralConnection`.

The [FCI+ record](claassen-et-al-2013-fci-plus.md) takes the ancestry of recorded separating sets as a premise of `hierarchy_ancestry`. For minimal separating sets in a DAG with selection nodes, `causes_of_minimal_separating_set` proves this ancestry statement.

## What remains open

Lemmas 3 and 4, the completeness results of Sections 4 and 5, and LoCI's Algorithm 2 and Theorem 1 remain open. Theorem 1's completeness argument uses augmented FCI completeness and Zhang's result on invariant arrowheads. The [Zhang (2008) record](zhang-2008-fci-orientation-rules.md) covers individual orientation rules. [Theorem 1, p. 7](https://arxiv.org/pdf/1202.3711#page=7) · [Discussion, p. 8](https://arxiv.org/pdf/1202.3711#page=8) · [Proof sketch of Theorem 1, p. 9](https://arxiv.org/pdf/1202.3711#page=9)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | UAI 2011, arXiv 1202.3711v1 | Source comparison of §2.1, Lemma 2 and Appendix A | `gpt-6.3-astra` | `persistent` | The two implications use minimal changes of dependence with the selection set fixed. The record limits its proof to the stated DAG setting. |
