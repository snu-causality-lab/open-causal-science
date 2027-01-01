# Richardson et al. (2023), nested Markov properties

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

## Graphical fixing

Definition 19 changes a random vertex to fixed and removes every edge
with an arrowhead at that vertex. Lemma 22 shows that each other
currently fixable vertex remains fixable. [Annals of Statistics 51(1), §2.11](https://doi.org/10.1214/22-AOS2253)

[Fixing.lean](../../OpenCausalScience/Papers/RichardsonEtAl2023/Fixing.lean)
represents the random set by a list. Its directed and bidirected walks
for the fixability test lie inside the current random set. In a CADMG
this suffices because a directed path cannot enter a fixed vertex and
a bidirected edge cannot meet one.

- `fixable_after_fixing` proves Lemma 22 by lifting any remaining
  descendant and district witnesses to the original graph. The
  monotonicity proof also works for the deletion of any other vertex.
- `fixings_remove_arrowheads_at_fixed_set` proves that repeated fixing
  deletes exactly the arrowheads at vertices in the chosen set.
- `same_graph_after_fixing_same_set` checks the graph part of
  Theorem 31. Two sequences with the same fixed set leave the same
  edges. `fixings_retain_random_complement` gives the final random
  set as the complement within the initial random set.
- `reachable_after_fixable_choice` concerns a retained random set.
  A valid order fixes its complement within the current random set.
  A random vertex is fixable when it has no other descendant in its
  district. Any currently fixable vertex in the complement can be
  chosen first while keeping the retained set reachable.

## Probability-kernel fixing

Definition 19 moves a random coordinate to the fixed inputs and divides
the current kernel by its conditional at the Markov blanket. Marginal
sums range over random coordinates. The values of already fixed inputs
are held fixed. Theorem 31 gives order invariance of the resulting kernel
under the nested Markov premise. Definition 27 imposes the global Markov
property at every valid fixing prefix. Definition 28 supplies the
alternative district factorization at every prefix.
[Version of record, §§2.11 and 3.1](https://doi.org/10.1214/22-AOS2253) ·
[arXiv v6, Appendix A.7](https://arxiv.org/pdf/1701.06686v6#page=50)

[KernelFixing.lean](../../OpenCausalScience/Papers/RichardsonEtAl2023/KernelFixing.lean)
computes the conditional as a ratio of two finite rational marginals
and proves positive tables supply positive divisors.
`cadmg_fix_preserves_positive_cells` propagates that support.
`PairDivisors.quotient_eq` proves the algebra in Lemma 30.
For two vertices in one district, the four divisors give both chain
decompositions of their common joint conditional. For vertices in
different districts, each fixing leaves the other's divisor unchanged.
`cadmg_kernel_order_invariant` then proves Theorem 31's order argument
for the finite quotient and the graphical fixability test, using the
two conditional identities at valid fixing prefixes.

The remaining probability obligation is to derive those local
identities and kernel normalization from the global nested Markov
or district factorization premises. The Lean theorem also uses the
full fixed input assignment in the quotient. Suppression of fixed
parameters outside the blanket follows from the source's Markov
property and is a separate graph-to-probability step.

At [CGA source `61cc073`](https://github.com/snu-causality-lab/cga/blob/61cc073a94cba296da1a539e0325eec16d5e355c/python/src/causal_graph_algorithms/fixing.py),
`CADMGKernel` stores a symbolic expression with explicit roles for
random and fixed variables. `fix_kernel` checks the graph sequence
and forms the same ratio of random-coordinate marginals. Normalization,
positivity and nested-Markov membership are caller premises. Two
equal evaluated kernels can have different symbolic expressions.
The [CGA fixing tests](https://github.com/snu-causality-lab/cga/blob/61cc073a94cba296da1a539e0325eec16d5e355c/tests/python/test_cadmg_fixing.py)
include a finite probability replay. The Lean results concern the
reference operations.

The arXiv v6 PDF used for the statements and Appendix A.7 has SHA-256
`029922595ad1304095ebb72e3d973eee4aa85c5ed6a79e7657f802d1734a0250`.

## Reachable closures

[ReachableClosure.lean](../../OpenCausalScience/Papers/RichardsonEtAl2023/ReachableClosure.lean)
extends graphical fixing to the reachable closure of a set of random
vertices, its smallest reachable superset. `reachableClosure` fixes
vertices outside the set while one is fixable. `reachableClosure_spec`
and `closure_unique` show that the result is the unique reachable
closure. The module also shows that reachable sets are closed under
intersection and that a closure can be computed inside any reachable
superset of the set. These statements follow §4.1 of Shpitser, Evans and
Richardson (2018) and are described in
[that record](shpitser-evans-richardson-2018-maximal-arid.md#reachable-closures).

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-19 | [arXiv:1701.06686v6](https://arxiv.org/abs/1701.06686v6) | Definitions 17/19, Lemma 22, Figure 3 and the graph part of Theorem 31. Independent enumeration for Figure 3(iv) found the orders `(1,3,2)`, `(3,1,2)` and `(3,2,1)` for fixing `{1,2,3}`. General kernel equality remains separate. | `gpt-6.2-sol` | `ultra` | [Source figure](https://arxiv.org/pdf/1701.06686v6#page=9) · [CGA fixture](https://github.com/snu-causality-lab/cga/blob/61cc073a94cba296da1a539e0325eec16d5e355c/tests/fixtures/papers/richardson_2023_fixing.json) |
| 2027-01-01 | Annals of Statistics 51 (2023) and arXiv 1701.06686v6 | Source comparison of §2.11, Definition 19 and Lemma 22 | `gpt-6.3-astra` | `persistent` | Fixing removes incoming arrowheads, and every other vertex that was fixable stays fixable. The kernel operation has additional premises. |
