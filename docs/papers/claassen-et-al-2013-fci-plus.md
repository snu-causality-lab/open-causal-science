# Claassen, Mooij and Heskes (2013), FCI+ and D-separating sets

<!-- topic: Discovery -->

[Paper index](../paper-checks.md) · [UAI 2013, Learning Sparse Causal Models is not NP-hard](https://proceedings.mlr.press/r11/claassen13a.html)

## When endpoint neighbors cannot separate a pair

Figure 4(b) shows a maximal ancestral graph in which every separator for `X,Y` needs a vertex outside their neighborhoods. The two short paths `X–U–Y` and `X–V–Y` force conditioning on their respective noncolliders. This opens both colliders on `X–U–Z–V–Y`, so that `Z`, a noncollider on that path, must also be conditioned on. [Figure 4(b) and Definition 2](https://raw.githubusercontent.com/mlresearch/r11/main/assets/claassen13a/claassen13a.pdf#page=5)

[DSeparatingHierarchy.lean](../../OpenCausalScience/Papers/ClaassenEtAl2013/DSeparatingHierarchy.lean) proves necessity for an arbitrary conditioning set on that graph in `Figure4B.every_separator_contains_uvz`. A separate finite path check in `Figure4B.uvz_separates` proves that the three vertices suffice. The theorem `Figure4B.z_not_adjacent_to_endpoints` records the constraint that prevents the initial adjacency search from finding this separator.

## Closure under recorded separating sets

Definition 5 builds a hierarchy by repeatedly adding recorded separator vertices for pairs already reached. The same module proves the closure and leastness of this construction in `hierarchy_is_closed` and `hierarchy_is_least`. Given the endpoint-or-selection ancestry premise from Lemma 2(2), `hierarchy_ancestry` derives that members of the hierarchy are ancestors of the seed or of selection variables. [Definition 5 and Lemma 7](https://raw.githubusercontent.com/mlresearch/r11/main/assets/claassen13a/claassen13a.pdf#page=6)

`hierarchy_mono` shows why a new separator may change which vertices a previously tried seed can reach. `Figure4B.z_in_neighbor_hierarchy` adds `Z` to the hierarchy seeded by `X,Y,U,V` from the `U,V` separation with `{Z}`. `Figure4B.augmentation_witnesses` checks that `X,Z` separate given `{V}` and become connected after adding `Y`, while `Y,Z` separate given `{U}` and become connected after adding `X`. These are the two applications of Lemma 2(1) for the arrowheads at the spurious `X–Y` link. `deleted_pair_is_nonadjacent` proves that an actual adjacency survives every exact separator test.

The ancestry property of minimal separators is a premise here. The general separation claim in Lemma 7, the general augmented-skeleton pattern in Lemma 4, and the FCI+ oracle algorithm's correctness and independence-test bound remain open in this formalization.

## Figure 5(a) separator

The drawn MAG keeps `X ← V ↔ Z` open given the caption's `{S,T,W}` because `V` is an unconditioned noncollider. `Figure5A.printed_xz_open_path` proves this with the explicit marked path. Adding `V` gives the separator `{S,T,V,W}`. Removing any one element from this corrected set reopens a path, as checked by `Figure5A.corrected_xz_single_deletions`. The caption's `{S,T,U,V,W,Z}` still separates `X,Y`. Both positive separation queries are checked by `Figure5A.corrected_and_printed_separate`. [Figure 5(a), p. 6](https://raw.githubusercontent.com/mlresearch/r11/main/assets/claassen13a/claassen13a.pdf#page=6)
