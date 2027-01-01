# Boutilier et al. (1996), context-specific independence in Bayesian networks

<!-- topic: Graphical Markov models -->

[Paper index](../paper-checks.md)

## Vacuous parents in a CPT-tree

A parent can be omitted from a child's conditional probability table in a
context if every path consistent with the context skips that parent's
test. The reduced CPT-tree follows the selected branch at each fixed
variable and recursively retains all branches at free variables.
[UAI 1996 proceedings, §3.1, Theorem 3.2](https://ai.stanford.edu/~koller/Papers/Boutilier%2Bal%3AUAI96.pdf#page=4)

[CPTTree.lean](../../OpenCausalScience/Papers/BoutilierEtAl1996/CPTTree.lean)
represents parents with their own value types and allows a leaf to store
an entire conditional probability row.

- `Tree.eval_restrict` proves that the reduced tree gives the same row for
  every complete assignment extending the context.
- `Tree.reads_along_restrict_iff` proves that a free parent is tested along
  an assignment's path exactly when the same path tests it in the
  reduced tree.
- `Tree.vacuous_of_no_consistent_path` proves equality of the local rows
  when only the absent parent changes, as in Theorem 3.2.

The statement concerns local rows. The converse construction in Theorem 3.3,
the syntactic occurrence criterion in Proposition 3.4, and graph-wide
CSI-separation soundness in Theorem 2.4 remain separate proof targets.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | UAI 1996 | Source comparison of §3.1, Theorems 3.2–3.3 and Proposition 3.4 | `gpt-6.3-astra` | `persistent` | Absence of a test on all consistent paths suffices for vacuity. The tree criterion concerns what the structure forces. |
