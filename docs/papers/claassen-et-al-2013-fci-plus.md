# Claassen, Mooij and Heskes (2013), FCI+ and D-separating sets

<!-- topic: Discovery -->

[Paper index](../paper-checks.md) · [UAI 2013, Learning Sparse Causal Models is not NP-hard](https://proceedings.mlr.press/r11/claassen13a.html)

> **Verified discrepancy** · [Figure 5(a), separator for X and Z](#figure-5a-separator) · The caption omits V, leaving the path X ← V ↔ Z open.

The checked UAI proceedings PDF has SHA-256
`449ae8a45dd39b9332b34bb60206509fba80d065d5ce89682418fd27829fb49b`.

## When endpoint neighbors cannot separate a pair

Figure 4(b) has directed edges `V → X`, `U → Y`, `Z → U`, and
`Z → V`, and bidirected edges `X ↔ U` and `Y ↔ V`. Every separator for
`X,Y` needs a vertex outside their neighborhoods. The two short paths `X–U–Y` and `X–V–Y` force conditioning on their respective noncolliders. This opens both colliders on `X–U–Z–V–Y`, so that `Z`, a noncollider on that path, must also be conditioned on. [Figure 4(b) and Definition 2](https://raw.githubusercontent.com/mlresearch/r11/main/assets/claassen13a/claassen13a.pdf#page=5)

[DSeparatingHierarchy.lean](../../OpenCausalScience/Papers/ClaassenEtAl2013/DSeparatingHierarchy.lean) proves necessity for an arbitrary conditioning set on that graph in `Figure4B.every_separator_contains_uvz`. A separate finite path check in `Figure4B.uvz_separates` proves that the three vertices suffice. The theorem `Figure4B.z_not_adjacent_to_endpoints` records the constraint that prevents the initial adjacency search from finding this separator.

## Closure under recorded separating sets

Definition 5 builds a hierarchy by repeatedly adding recorded separator vertices for pairs already reached. The same module proves the closure and leastness of this construction in `hierarchy_is_closed` and `hierarchy_is_least`. Given the endpoint-or-selection ancestry premise from Lemma 2(2), `hierarchy_ancestry` derives that members of the hierarchy are ancestors of the seed or of selection variables. [Definition 5 and Lemma 7](https://raw.githubusercontent.com/mlresearch/r11/main/assets/claassen13a/claassen13a.pdf#page=6)

`hierarchy_mono` shows why a new separator may change which vertices a previously tried seed can reach. `Figure4B.z_in_neighbor_hierarchy` adds `Z` to the hierarchy seeded by `X,Y,U,V` from the `U,V` separation with `{Z}`. `Figure4B.augmentation_witnesses` checks that `X,Z` separate given `{V}` and become connected after adding `Y`, while `Y,Z` separate given `{U}` and become connected after adding `X`. These are the two applications of Lemma 2(1) for the arrowheads at the spurious `X–Y` link. `deleted_pair_is_nonadjacent` proves that an actual adjacency survives every exact separator test.

The ancestry property of minimal separators is a premise of
`hierarchy_ancestry`. The [Claassen–Heskes companion](claassen-heskes-2011-logical-causal-discovery.md#lemma-2)
proves the corresponding statement for d-separation in a DAG with
selection nodes. The general separation claim in Lemma 7, the general augmented-skeleton pattern in Lemma 4, and the FCI+ oracle algorithm's correctness and independence-test bound remain open in this formalization.

## Figure 5(a) separator

The drawn MAG has directed edges `W → S`, `W → T`, `S → Z`,
`T → X`, `Z → U`, `V → X`, and `U → Y`, and bidirected edges
`S ↔ X`, `T ↔ Z`, `Z ↔ V`, `X ↔ U`, and `V ↔ Y`.
The caption's `{S,T,W}` leaves `X ← V ↔ Z` open because `V` is
an unconditioned noncollider. `Figure5A.printed_xz_open_path` proves
this directly. `Figure5A.corrected_and_printed_separate` checks that
`{S,T,V,W}` separates `X,Z` and that the caption's `{S,T,U,V,W,Z}`
separates `X,Y`. In the drawn graph, the short paths `X ← V ↔ Z`,
`X ← T ↔ Z`, and `X ↔ S → Z` force `V,T,S` into every separator.
Conditioning on `S,T` opens the colliders on the path
`X ↔ S ← W → T ↔ Z`, so every separator must also include `W`.
[Figure 5(a), p. 6](https://raw.githubusercontent.com/mlresearch/r11/main/assets/claassen13a/claassen13a.pdf#page=6)

The CGA replay uses `fci_plus_oracle_skeleton` with a literal
marked-path oracle. It recovers `{U,V,Z}` in Figure 4(b). In
Figure 5(a), the oracle finds `{S,T,V,W}` as the unique
inclusion-minimal separator for `X,Z`. The FCI+ result
removes `X–Z` followed by `X–Y`. Run the Lean check
from the OCS checkout and the two figure replays from the CGA checkout.

```sh
lake build +OpenCausalScience.Papers.ClaassenEtAl2013.DSeparatingHierarchy
```

```sh
python -m pytest tests/python/test_fci_plus.py -k 'figure_4b or figure_5a'
```

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | UAI 2013, PMLR R11 | Source comparison of Figures 4(b) and 5(a), Definition 5 | `gpt-6.3-astra` | `persistent` | The printed separator in Figure 5(a) lacks V. The path X←V↔Z remains open. The hierarchy has a separate ancestry premise. |
