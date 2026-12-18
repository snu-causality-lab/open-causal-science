# Kumor, Chen and Bareinboim (2019), instrumental cutsets

<!-- topic: Linear graphical models -->

[Paper index](../paper-checks.md) · [NeurIPS 2019 proceedings and supplement](https://proceedings.neurips.cc/paper_files/paper/2019/hash/2a845d4d23b883acb632fefd814e175f-Abstract.html)

## Figure 2(b) and the covariance ratio

Theorem 5.1 gives a sufficient criterion for generic identification of an edge coefficient in a linear SCM. The target is `x₁ → y` in Figure 2(b), with sources `{z₁,z₂}`, fixed parent set `{x₂}`, and no previously identified coefficients. The [Lean companion](../../OpenCausalScience/Papers/KumorEtAl2019/InstrumentalCutsets.lean) checks two vertex-disjoint trek-flow paths to each of `{x₂,x₁}` and `{x₂,y}` in the original two-copy graph. After removing the right-side `x₁ → y` arrow, there is no disjoint pair to `{x₂,y}`. Both sources have no incoming arrows and are distinct from `y` and its bidirected neighbors.

With the fixed covariance columns held constant, `coefficient_from_cutset_moments` proves the minor ratio given the linear moment identity, the zero residual minor, and the nonzero denominator. In an exact realization of Figure 2(b), the fixed, treatment and outcome columns are `(1,1)`, `(1,0)` and `(10,8)`. The resulting ratio is `2`. CGA checks supplied source and parent sets in the no-known-coefficient case and evaluates the ratio on supplied exact covariance columns.

## Published notation and remaining proof scope

The main statement uses `|S|=|T|+1`, as required for its square minors. Its repeat in Appendix A.4 prints `|S|=|T|−1`. The general auxiliary-flow graph also has a mismatch. Definition 3.2 prints the variance edge to the ordinary right copy `i′`, whereas Figure 3(e) connects it to the auxiliary right copy `i′*`. For an isolated vertex, only the latter supplies the variance on a path to its own auxiliary right copy. The graph replay and CGA checker use the ordinary two-copy graph from Appendix A.1, which suffices for the documented no-known-coefficient case.

The generic rank implication from disjoint paths, the full auxiliary-flow case, and the search and iteration algorithms of Theorem 5.2 and Algorithms 2 and 5 remain open in Lean.
