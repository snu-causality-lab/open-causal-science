# Ahmaditeshnizi, Salehkaleybar, and Kiyavash (2020), LazyIter

<!-- topic: Experimental design -->

[Paper index](../paper-checks.md)

> **Verified discrepancy** · [Algorithm 4, the batch search](#algorithm-4) · The output header gives one target, but §5.2 chooses a batch of separate singleton experiments. The printed recursion also lacks the empty-target case and calls LazyIter on the original graph.

## Algorithm 4

Section 5.2 starts from a connected undirected chordal essential graph. It
chooses an additive-cost-feasible batch of separate singleton interventions
that maximizes the worst-case number of newly oriented edges. The
observational class is assumed known and the intervention reveals all
directions across its cut. [ICML 2020 proceedings, pp. 125–133](https://proceedings.mlr.press/v119/ahmaditeshnizi20a.html) ·
[§5.2 and Algorithm 4](https://proceedings.mlr.press/v119/ahmaditeshnizi20a/ahmaditeshnizi20a.pdf#page=7)

- Line 2 lists a singleton output. Lines 5–12 compare and return subsets of
  vertices, each indexing a separate experiment.
- The initial incumbent is empty, and recursive calls can also receive an
  empty target set. The choice in line 18 requires a nonempty set. The
  empty batch scores zero in an undirected observational component.
- Equation (4) takes the intervention outcome on the current induced
  component. The call in line 19 displays the original graph.

## Exact cut-signature checks

[BudgetedDesign.lean](../../OpenCausalScience/Papers/AhmaditeshniziEtAl2020/BudgetedDesign.lean)
keeps the acyclic orientations without unshielded colliders, filters them
by agreement on the observed cut directions, and counts directions on
which all compatible DAGs agree. It minimizes this count over the possible
true DAGs. `forced_mono` proves that an edge determined by one cut stays
determined when the cut reveals additional edge directions.

- `triangle_separate_vs_joint` checks that two singleton experiments on a
  triangle guarantee three orientations. Grouping those targets into one
  experiment guarantees two.
- `author_fixture_exact_masks` enumerates the 22 observational DAGs of
  the seven-vertex skeleton in the [authors' Python usage example](https://github.com/teshnizi/LazyIter#usage).
  `author_fixture_budgeted_design` adds costs of one for vertices 0 and 4
  and three for all other vertices. The feasible scores at budget two are
  0 for the empty batch, 4 for either singleton, and 8 for the two
  singleton experiments together. Budget zero admits only the empty batch.

The graph decomposition in Lemma 2 and the general dynamic-programming
recurrence in Proposition 2 remain open in Lean.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | ICML 2020 | Source comparison of §5.2 and Algorithm 4, lines 2–20 | `gpt-6.3-astra` | `persistent` | The header names one target. The loop selects a subset, and line 19 calls LazyIter on G. The empty-target case is an implementation choice. |
