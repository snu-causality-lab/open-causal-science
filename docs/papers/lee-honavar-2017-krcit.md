# Lee and Honavar (2017), a kernel conditional independence test for relational data

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)

> **Verified counterexample** · [Section 4.3, Conditions 4 and 5](#section-43-conditions-4-and-5) · Three identically distributed rows can satisfy the stated pairwise independence conditions and fail to be jointly independent.

The source is Sanghack Lee and Vasant Honavar, *A Kernel Conditional
Independence Test for Relational Data*, UAI 2017, PMLR R15, pp. 11–20.
The proceedings PDF has SHA-256
`783d846ae9d6fae53b3e8b4b631aac10ce876b27065d1f8448bd548e7092b39d`.
[Proceedings](https://proceedings.mlr.press/r15/lee17a.html)

The declarations below are in
[`OpenCausalScienceAnalysis.Papers.LeeHonavar2017KRCIT.RelationalKernelCI`](../../analysis/OpenCausalScienceAnalysis/Papers/LeeHonavar2017KRCIT/RelationalKernelCI.lean).

## Section 3.1, Propositions 1 and 2

`same_law_of_tied_ancestor_noises` uses two independent noise families with
matching coordinate laws after reindexing. Applying the same measurable
structural computation gives equal output laws.
`independent_of_disjoint_ancestor_noises` gives independence for two measurable
outputs that use disjoint subsets of one jointly independent noise family.
The Lean statements take the structural computations and noise hypotheses
as inputs.

## Section 4.1, Equations (1) and (2), and Section 4.4, Algorithm 1

`convolution_posSemidef` proves that the finite R-convolution Gram matrix is
positive semidefinite when its item-attribute Gram matrix is.
`dirac_shortest_path_gram_posSemidef` counts matches of shortest-path
signatures with source label, target label and distance.
`item_attribute_gram_posSemidef` and `conditioning_gram_posSemidef` prove
positive semidefiniteness for the entrywise kernel products. The pinned
implementation multiplies the Gram entries in the conditioning step.
`matrix_product_can_fail_to_be_a_gram` checks that ordinary matrix
multiplication of two positive semidefinite matrices can lose symmetry.
[Implementation](https://github.com/sanghack81/KRCIT/blob/80c9071b8dc62c2d23e10a7d3ab531a6696bfe8a/uai2017experiments/new_algos.py#L83-L91)

## Section 4.3, Conditions 4 and 5

`pooled_eq_common_joint` proves that mixing a common conditional row law
preserves that law. Under the null, `pooled_factors_of_common_right` proves
that within-row conditional factorization and a common conditional right
margin suffice for factorization of the mixture. Both results concern
finite probability tables within a fixed stratum.
`equal_unconditional_row_laws_allow_conditional_mixture_dependence`
shows why the common law must be conditional on that stratum. The examples
`pooling_can_create_dependence` and `pooling_can_cancel_dependence` check two
ways pooling changes independence.

`pairwise_and_homogeneous_not_iid` uses independent fair bits $A$ and $B$
and the three rows $A$, $B$, and their exclusive OR. It verifies equal
row laws and independence of each pair. The probability of three zeros
is $1/4$, compared with $1/8$ under joint independence. The remaining row
entries and conditioning variables can be taken constant, so the example
applies to the stated pairwise clauses in both Conditions 4 and 5.
Within a stratum, a common conditional row law together with conditional
joint independence gives the sampling factorization. The counterexample
concerns the sampling argument. Calibration and empirical performance of
the kernel test are separate questions.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | UAI 2017, PMLR R15 | Source comparison of §4.3, Conditions 4–5 and Algorithm 1 | `gpt-6.3-astra` | `persistent` | Pairwise independence in the displayed conditions need not give joint independence. The witness concerns the row assumption. |
