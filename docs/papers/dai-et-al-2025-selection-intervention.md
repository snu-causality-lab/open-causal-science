# Dai et al. (2025), when selection meets intervention

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)

The clinical-trial example has system variables $X_1,X_2$ and a selection
node $S_1$. The observational DAG has $X_1\to S_1\leftarrow X_2$ and the projection conditions on $S_1$.
In the twin DAG for a target at $X_1$, the arrows are
$\zeta\to X_1$, $\epsilon_1\to X_1$, $\epsilon_1\to X_1^\star$,
$X_1^\star\to S^\star$, and $X_2\to S^\star$.
The projection conditions on $S^\star$ and hides $\epsilon_1,X_1^\star$.
[ICLR 2025, Figures 3(a,b)](https://proceedings.iclr.cc/paper_files/paper/2025/file/9edce07129d2ec4c511a8783eb3d81b5-Paper-Conference.pdf#page=5)

[ClinicalProjection.lean](../../OpenCausalScience/Papers/DaiEtAl2025/ClinicalProjection.lean)
uses the selected DAG's d-separation answers for adjacency and Definition 4's
ancestry rule for marks. It checks Figure 4(a)'s undirected edge $X_1-X_2$
and Figure 4(b)'s collider $\zeta\to X_1\leftarrow X_2$, with the isolated
$\zeta$ shown in the observational panel. The check covers 24 queries across the two diagrams. In each diagram
it takes every ordered pair from $\zeta,X_1,X_2$ and either includes or
omits the third vertex from the conditioning set, in addition to the
diagram's fixed selection node. It compares d-separation to m-separation
in the displayed graph. In particular, the indicator $\zeta$ and $X_2$ are
separated given selection alone, and connected when additionally
conditioning on $X_1$.
[ICLR 2025, §3.3.1, Definitions 3–4 and Figures 4(a,b)](https://proceedings.iclr.cc/paper_files/paper/2025/file/9edce07129d2ec4c511a8783eb3d81b5-Paper-Conference.pdf#page=7)

The general twin-graph projection, its inducing-path characterization,
and CDIS soundness remain open in Lean. The paper conjectures CDIS
completeness.
[ICLR 2025, Theorem 3 and following discussion](https://proceedings.iclr.cc/paper_files/paper/2025/file/9edce07129d2ec4c511a8783eb3d81b5-Paper-Conference.pdf#page=9)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | ICLR 2025 | Source comparison of Definition 4, Figure 4 and Theorem 3 | `gpt-6.3-astra` | `persistent` | The projection conditions on the selection node. The text presents CDIS completeness as a conjecture. |
