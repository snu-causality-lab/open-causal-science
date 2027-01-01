# Zhou, Elahi and Kocaoglu (2025), characterization and learning from hard interventions

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)

Each augmented pair graph contains two copies of the post-intervention
graph, cut at their respective intervention targets. A common
exogenous indicator $F$ points to each copy of every vertex in the
target symmetric difference. The source also uses MAG projections
of these pair graphs to characterize interventional equivalence.
[NeurIPS 2025 proceedings](https://proceedings.neurips.cc/paper_files/paper/2025/hash/6ff3e124a89678abb0dd5ffc322f0700-Abstract-Conference.html)

## Separation within one arm

[TwinAugmentation.lean](../../OpenCausalScience/Papers/ZhouElahiKocaoglu2025/TwinAugmentation.lean)
proves the within-arm equivalence in Proposition 4.4(1). The proof
takes one arm with its original edges, a shared root outside it, and
the assumption that every edge leaving the arm goes to that root.
Conditioning on $F$ stops any walk that leaves the arm through $F$,
since the root can only be a noncollider. Directed ancestry
starting inside the arm also stays inside it. Hence adding $F$ to
the conditioning set leaves all within-arm m-separation decisions
unchanged when the query endpoints are in the arm. In the paper's
query, the given set in the arm already includes that regime's targets.
[Definition 4.3 and Proposition 4.4](https://proceedings.neurips.cc/paper_files/paper/2025/file/6ff3e124a89678abb0dd5ffc322f0700-Paper-Conference.pdf#page=6)

A finite replay uses the raw pair graph underlying Figure 1(c), for
$do(X)$ and $do(Z)$ on $X\to Y\to Z$ with $Y\leftrightarrow Z$.
It checks the bidirected edge that survives in the $do(X)$ arm and
is cut in the $do(Z)$ arm, two within-arm dependencies and the
blocking of a cross-arm fork by conditioning on $F$.
[Figure 1](https://proceedings.neurips.cc/paper_files/paper/2025/file/6ff3e124a89678abb0dd5ffc322f0700-Paper-Conference.pdf#page=8)

The cross-regime invariances of Proposition 3.2 and Proposition
4.4(2), the general equivalence characterization, and learner
soundness in Theorem 6.3 remain separate from this check.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | NeurIPS 2025 | Source comparison of Definition 4.3, Proposition 4.4 and Figure 1(c) | `gpt-6.3-astra` | `persistent` | The pair construction cuts each arm at its own targets and connects the indicator to the symmetric difference in both copies. |
