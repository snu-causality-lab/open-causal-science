# Forré and Mooij (2020), causal calculus with cycles and selection

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

## Figure 1 adjustment graph

The figure has a feedback cycle `Z₀ → L₁ → W → Z₀`, a bidirected edge `L₁ ↔ Y`, the intervention indicator `Iₓ → X`, and selection through `Z₁ → S`. With `L = {L₁, L₂}` and `Z₊ = {Z₁, Z₂}`, `figure1_adjustment_conditions` proves all four σ-separation premises of Theorem 8.2 on the displayed graph. `figure1_adjustment_conditions_after_fixing_w` checks the same four premises after removing the arrow into `W`. `feedback_component_broken` confirms that the intervention splits the displayed feedback component. [UAI proceedings, Theorem 8.2 and Figure 1](https://proceedings.mlr.press/v115/forre20a/forre20a.pdf#page=7) [Figure1.lean](../../OpenCausalScience/Papers/ForreMooij2020/Figure1.lean)

The selection premise conditions on `Z₁` and `Z₂`. If `Z₁` is omitted while the other conditioning variables are kept, `selection_path_without_z₁` proves that `Y ← L₂ → Z₂ ← Z₁ → S` is σ-open. Conditioning on the collider `Z₂` activates that path. [Figure1.lean](../../OpenCausalScience/Papers/ForreMooij2020/Figure1.lean)

Definition 4.2 requires each collider on an open walk to be in the
conditioning set. The shared Lean checker also allows directed ancestors
of that set. Every walk open under Definition 4.2 therefore passes the
Lean turn condition, so each proved separation implies the corresponding
published separation. The explicit non-separation witness conditions on
its collider itself. [UAI proceedings, Definitions 4.2–4.3](https://proceedings.mlr.press/v115/forre20a/forre20a.pdf#page=4)

These results verify the graphical premises on the published figure. The passage from σ-separation to probabilistic independences and the general adjustment formula require the ioSCM semantics and results in Theorem 5.2, Proposition 6.2, and Theorem 8.2. [UAI proceedings, §§5–8](https://proceedings.mlr.press/v115/forre20a/forre20a.pdf#page=5)

## Consolidated districts

Definition 9.1 adds directed strongly connected components to the bidirected connections used to form districts. `mem_consolidatedDistrict_iff` proves that the finite search returns exactly the vertices reachable by those two kinds of steps. `same_consolidated_district_equivalence` proves that membership is an equivalence relation, and `same_members_of_shared_vertex` proves that overlapping districts have the same members. These are graph results for the district operation used in §9. Kernel factorization and the recursive cyclic ID algorithm remain separate obligations. [UAI proceedings, Definition 9.1](https://proceedings.mlr.press/v115/forre20a/forre20a.pdf#page=8) [ConsolidatedDistrict.lean](../../OpenCausalScience/Papers/ForreMooij2020/ConsolidatedDistrict.lean)

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | PMLR 115 (2020) | Source comparison of Figure 1, Definition 4.2 and Theorem 8.2 | `gpt-6.3-astra` | `persistent` | The example uses a feedback component. The walk criterion and the adjustment conclusion serve different purposes. |
