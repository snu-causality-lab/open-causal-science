# Claassen and Bucur (2022), Greedy PAG Search

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)
· [UAI 2022, Greedy equivalence search in the presence of latent confounders](https://proceedings.mlr.press/v180/claassen22a.html)

> **Verified discrepancy** · [Endpoint condition in Algorithm 2](#endpoint-condition-in-algorithm-2) · The proceedings' R4′ would replace a head with a tail on the paper's own Figure 1. The supplement requires a circle.

The proceedings PDF has SHA-256
`ff4010ceed650071a4657f341d03655283e5c846dfa5a18032d00fa3b77046f4`.
The supplement PDF has SHA-256
`53bb91837735cdbb417ae7944854e883d8c121bdb6eeda9831af32368b472854`.

## The ordered triples in Figure 1

Definition 2 starts with unshielded triples, then uses earlier collider and
noncollider triples to derive new orders. Figure 1 has directed edges
`A → B`, `B → E`, and `C → E`, and bidirected edges `B ↔ C`,
`C ↔ D`, and `D ↔ E`. The collider
`A–B–C` and the noncollider `A–B–E` supply order 1 for `B–C–E`. That
noncollider and the collider `B–C–D` then supply order 2 for `C–D–E`.
[Definition 2, Figure 1, and Table 1, p. 445](https://proceedings.mlr.press/v180/claassen22a/claassen22a.pdf#page=3)

[OrderedTriples.lean](../../OpenCausalScience/Papers/ClaassenBucur2022/OrderedTriples.lean)
uses the shared endpoint-marked graph. Its cumulative recursion considers
either choice of first endpoint. For every finite input, `ordered_succ_iff`
relates a successful round to the earlier-round and extension conditions,
and `ordered_mono` preserves triples across later rounds. `Figure1.table_one`
checks the exact published collider and noncollider lists and finds no
further triples in the next round.

[OrderedClosure.lean](../../OpenCausalScience/Papers/ClaassenBucur2022/OrderedClosure.lean)
proves that the union of all rounds is the least set containing the
unshielded triples and closed under the two extension rules.
`completed_insertions_iff_rounds` proves membership agreement for an
insertion worklist that starts with the unshielded triples, adds only enabled
triples, and terminates with a closed set. This result expresses the
worklist's closure contract. The equivalence with discriminating paths
in Lemma 2 and the running-time analysis of Algorithm 1 remain open here.
[Algorithm 1, p. 446](https://proceedings.mlr.press/v180/claassen22a/claassen22a.pdf#page=4)

## Endpoint condition in Algorithm 2

The main text of R4′ allows `U *→ Y`, while the supplement's statement
requires `U o→ Y`. Figure 1 separates the two versions. Definition 4 and
Table 1 already put a head at `D` on `D ↔ E` in the core PAG. R1 orients
`B → E`, and R2 fixes the heads at `E` on `C → E` and at `D` on
`C ↔ D`. The resulting marks are those of the Figure 1 MAG except
for `A o→ B`. The circle at `A` has no incoming head to trigger R1–R3.
The path `A o→ B ↔ C ↔ D ↔ E` supplies the trigger with `A,E`
nonadjacent and `B,C` in one bidirected district of the graph induced
by the parents of `E`. With `X=A`, `Z=B`, `Y=E`, `U=D`, and
`Z′=C`, the printed rule asks for a tail at `D` on `D ↔ E`.
The supplement requires `D o→ E`, so the arrowhead at `D` remains.
[Proceedings, p. 446](https://proceedings.mlr.press/v180/claassen22a/claassen22a.pdf#page=4)
· [Supplement, Lemma 1 of its subsection on R4′](https://proceedings.mlr.press/v180/claassen22a/claassen22a-supp.pdf#page=2)

[R4Prime.lean](../../OpenCausalScience/Papers/ClaassenBucur2022/R4Prime.lean)
checks the table-derived core, each refinement in the example, the
printed trigger and the failure of its circle guard. It also establishes
ancestrality and the maximality separator condition for the source MAG.
The authors' MATLAB routine checks for a circle at the source before
orienting it and uses bidirected components of the subgraph induced by
the parents. A separate Lean graph `B ↔ M ↔ C` with `B,C` parents of
`E` shows how intersecting a full district with the parents would wrongly
keep `B,C` connected through the nonparent `M`.
[Authors' source and district erratum](https://github.com/tomc-ghub/gps_uai2022/blob/aaf650be0abf7b4eb48d7b344bbcd5a962f2fc00/mec_to_cpag.m#L213-L250)

This checks a conflict in the proceedings' literal endpoint condition.
The general soundness of the guarded rule and the completed-PAG guarantee
in Lemma 4 remain separate. The baseline neighbor operators and the
greedy score search are also separate targets.
[Algorithms 1–3 and Section 4.1, pp. 446–448](https://proceedings.mlr.press/v180/claassen22a/claassen22a.pdf#page=4)

Build the ordered closure and the rule witness from the Open Causal
Science checkout. From the Causal Graph Algorithms checkout, run
`test_gps_table_one`. The test checks the literal Table 1 triples
and compares `gps_completed_pag` with `ClosedPAG.from_mag` on Figure 1.

```sh
lake build +OpenCausalScience.Papers.ClaassenBucur2022.OrderedClosure \
  +OpenCausalScience.Papers.ClaassenBucur2022.R4Prime
```

```sh
python -m pytest tests/python/test_greedy_pag_search.py::test_gps_table_one
```

## Review history

| Reviewed (YYYY-MM-DD) | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-31 | UAI 2022 proceedings and supplement, with the authors' MATLAB R4′ routine | Definition 2 closure and Figure 1/Table 1. Compared and verified the endpoint restriction in R4′, with a separate district example. | not recorded | not recorded | OrderedClosure.lean and R4Prime.lean |
| 2027-01-01 | UAI 2022, paper and supplement | Source comparison of Figure 1 and Algorithm 2, R4′ | `gpt-6.3-astra` | `persistent` | The main rule admits an arrowhead where the supplement requires a circle. The two versions differ on the indicated edge. |
