# Zhou, Elahi and Kocaoglu (2024), sample-efficient Bayesian learning from interventions

<!-- topic: Experimental design -->

[Paper index](../paper-checks.md)

Zhou, Elahi and Kocaoglu initialize an observational equivalence class
and update posterior probabilities over interventional cut
configurations. Under a uniform prior over observational DAGs, Eq. (8)
weights each cut by the number of graphs that realize it.
[NeurIPS 2024 proceedings](https://proceedings.neurips.cc/paper_files/paper/2024/hash/113e6f1d94af5df4f306fbcb3f82339f-Abstract-Conference.html)

## Cut counts and edge coverage

[CutPriors.lean](../../OpenCausalScience/Papers/ZhouElahiKocaoglu2024/CutPriors.lean)
proves that counts over distinct cut signatures sum to the number of
entries in a covered DAG list. With a nonempty list containing every
observational DAG exactly once, this identifies the denominator of
Eq. (8) with the original class size. The triangle replay targets
vertex 0. Across the six complete-DAG orders, the parent sets
$\varnothing,\{1,2\},\{1\},\{2\}$ have counts $2,2,1,1$, giving
prior masses $1/3,1/3,1/6,1/6$. The edge between vertices 1 and 2
does not enter the singleton cut signature.
[Eq. (8)](https://proceedings.neurips.cc/paper_files/paper/2024/file/113e6f1d94af5df4f306fbcb3f82339f-Paper-Conference.pdf#page=7)

For Definition 4, Lean also checks that two orientations on a common
skeleton agree when the available cuts separate every edge and the
two orientations agree on every cut edge. This is the recovery step
after the cut orientations have been identified. The source's class
enumeration by Meek closure, component product in Eq. (7), interventional
likelihood, posterior bound and sampling policy have separate obligations.
[Definition 4 and Algorithm 3](https://proceedings.neurips.cc/paper_files/paper/2024/file/113e6f1d94af5df4f306fbcb3f82339f-Paper-Conference.pdf#page=18)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | NeurIPS 2024 | Source comparison of Definition 4 and Algorithm 3 | `gpt-6.3-astra` | `persistent` | The separating system covers the graph edges. Counting list entries describes the finite update under the specified prior and observation model. |
