# Duarte and Solus (2026), context-specific trees

<!-- topic: Identification -->

[JRSS B, Representation of context-specific causal models with observational and interventional data](https://doi.org/10.1093/jrsssb/qkaf059)

## Conditional distributions within a stage

In a CStree, each position in the variable order partitions its preceding assignments into stages defined by partial assignments. The stage determines the next variable's conditional factor. The journal version appeared online in 2025 and in volume 88 in 2026. [Definition 1 and Equations (6) and (8), Section 3.1](https://academic.oup.com/jrsssb/article/88/2/567/8273644)

[StageConditionals.lean](../../OpenCausalScience/Papers/DuarteSolus2026/StageConditionals.lean) formalizes this direction of Equation (8) in finite rational probability. Given normalized kernels at the later positions, `remaining_mass_eq_one` sums out all later variables. On a supported prefix, `next_conditional_eq_stage_kernel` recovers the stage's kernel by dividing the joint mass by the prefix mass. Consequently, `same_stage_conditional` proves that two supported prefixes in the same stage yield the same next-variable distribution.

The result assumes the stage partition, its assignment to prefixes, and the sequential factorization. It covers the equality of conditional distributions underlying Equation (6). Constructing the stages from context constraints, the global Markov and equivalence results, and their interventional extensions remain open here.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | JRSS B 88 (2026) and arXiv 2101.09271v4 | Source comparison of Journal §3.1 and preprint Definition 3.1 | `gpt-6.3-astra` | `persistent` | Positions in the same stage share the conditional factor. The journal dates are 2025 online and 2026 in the issue. |
