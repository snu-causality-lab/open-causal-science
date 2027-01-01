# Chen and Darwiche (2024), identifying causal effects under functional dependencies

<!-- topic: Identification -->

[Paper index](../paper-checks.md) · [NeurIPS 2024 proceedings](https://proceedings.neurips.cc/paper_files/paper/2024/hash/9e4b14eb6f16fe7b5818a8d633a0606a-Abstract-Conference.html) · [Entropy version](https://doi.org/10.3390/e26121061)

## Graph operations and examples

A declared functional vertex has a deterministic conditional distribution given its parents. The actual function can be unknown. The paper excludes functional roots. The numbering below follows the NeurIPS version.

[FunctionalElimination.lean](../../OpenCausalScience/Papers/ChenDarwiche2024/FunctionalElimination.lean) proves the surviving-arrow rule for functional elimination in Definition 9 and that eliminating two distinct vertices in either order gives the same arrows. The executable closure in Proposition 10 computes the least set containing the conditioned variables and including a functional vertex whenever all its parents are already included. The proofs use the DAG rank to bound the recursion. Figure 2 changes from d-connected to d-separated after adding the functional vertices `C,D` to the conditioning set `{A}` for the query between `G` and `I`.

For Definition 12, the module composes elimination of the listed functional vertices with the existing DAG latent projection. In Figure 3, ordinary projection has the bow `X → Y` and `X ↔ Y`. Eliminating hidden functional `B` yields `A → X`, `A → Y` and `X → Y`. In Figure 4, the two projected graphs agree on all arrows and ordinary projection alone has `C ↔ F`. CGA applies the existing ID routine to both graphs in Figures 3 and 4 and reproduces the failure and success, respectively.

## Identification scope

Theorem 13 gives a general reduction by removing the hidden functional variables. Corollary 14 then applies ordinary ID to the functional projection when all functional variables are hidden and the joint observed distribution is strictly positive. Its right-hand graph tuple prints `G` where the preceding sentence and following Figure 4 calculation use the functional projection `G′`. The corresponding Corollary 3 in the Entropy version has the same notation.

Lean checks the graph operations and figure comparisons above. The equivalence of the two original D-separation definitions, the general probabilistic reduction in Theorem 13 and elimination of observed functional vertices remain open in this companion.

## Review history

Reviewed proceedings or journal PDF SHA-256 `3533baa28531e2dc36a9ee4803c320f54e005ec86a586a8084148b6f9fb3157c`. The [Entropy journal article](https://doi.org/10.3390/e26121061) was used for the Corollary 3 notation comparison.

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-18 | [NeurIPS 2024 proceedings](https://doi.org/10.52202/079017-2761) | Graph operations and Figures 2–4. Compared Corollary 14’s graph name with Corollary 3 in the journal edition. | `gpt-6.2-sol` | `ultra` | [Graph operations](#graph-operations-and-examples) · [Identification scope](#identification-scope) |
| 2027-01-01 | NeurIPS 2024 and Entropy 26, 1061 | Source comparison of Theorem 13, Corollary 14 and journal Corollary 3 | `gpt-6.3-astra` | `persistent` | Both corollaries print G in the final tuple despite defining the functional projection G′. The positivity assumption is explicit. |
