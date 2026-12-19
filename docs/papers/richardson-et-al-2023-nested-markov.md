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
- `reachable_after_fixable_choice` proves that when a target has a valid
  fixing order, any currently fixable vertex outside that target can
  be chosen first and the rest of the target remains reachable.

The probability-kernel part of Theorem 31 and the nested factorization
characterizations require additional results. [Version of record, §3.1](https://doi.org/10.1214/22-AOS2253)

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
| 2026-12-19 | [arXiv:1701.06686v6](https://arxiv.org/abs/1701.06686v6) | Definitions 17/19, Lemma 22, Figure 3 and the graph part of Theorem 31. Independently enumerated the three valid orders. General kernel equality remains separate. | `gpt-6.2-sol` | `ultra` | [Graphical fixing](#graphical-fixing) |
