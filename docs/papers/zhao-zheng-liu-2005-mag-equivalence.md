# Zhao, Zheng and Liu (2005), minimal collider paths in MAGs

<!-- topic: Graph equivalence -->

[Paper index](../paper-checks.md)

Theorem 2.1 characterizes equivalent maximal ancestral graphs (MAGs) by their skeletons and minimal collider paths. The Lean companion proves steps of necessity. Its graphs must agree on m-separation for every pair of distinct endpoints and every conditioning set excluding both endpoints. Maximality supplies a separator for each nonadjacent pair. [Theorem 2.1](https://files.sciengine.com/pdfs/1006-9283/RwHHFBSrAywG9iMad.pdf#page=5)

- `UnshieldedChain.transfer` carries every unshielded collider triple across the equivalence. A minimal collider path with an interior vertex has nonadjacent endpoints.
- `MatchedPrefix.transfer` carries the edges from interior prefix vertices to the discrimination endpoint into the second graph if the earlier collider triples agree. If the prefix discriminates in both graphs, `common_discriminating_status` transfers the final collider status using a shared separator.
- `minimal_path_transfer_of_collider_paths` reduces invariance of minimality to collider-path transfer in both directions. A shorter path in the second graph would have a minimal collider subsequence that transfers back. [MinimalColliderPaths.lean](../../OpenCausalScience/Papers/ZhaoEtAl2005/MinimalColliderPaths.lean)

The remaining necessity step constructs and orders discriminating prefixes for the shielded triples on a minimal collider path. Sufficiency and Theorem 3.2's characterization of MAGs admitting an equivalent DAG remain separate. The [local background knowledge companion](wang-qin-zhou-2023-local-background-knowledge.md) still assumes its initial PAG display condition.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | Science in China Series A 48 (2005) | Source comparison of Theorem 2.1 | `gpt-6.3-astra` | `persistent` | The equivalence statement requires the same skeleton and minimal collider paths in maximal ancestral graphs. |
