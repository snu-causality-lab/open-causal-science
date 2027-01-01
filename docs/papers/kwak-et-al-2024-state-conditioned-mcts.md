# Kwak et al. (2024), MCTS with state-conditioned action abstraction

<!-- topic: Causal decision making -->

[Paper index](../paper-checks.md)

> **Verified counterexample** · [Extension beyond behavior support](#behavior-support) · Support-restricted CSI can hold even though uniformly completing the dropped action coordinate lowers successor reward.

The checks use *Efficient Monte Carlo Tree Search via On-the-Fly State-Conditioned Action Abstraction*, UAI 2024, PMLR 244, pp. 2076–2093. The proceedings PDF has SHA-256 `c9498bbe9512c885b4321fe4d5d7f35b5905ec3f2941228a962e762cec486408`.
[Proceedings and PDF](https://proceedings.mlr.press/v244/kwak24a.html)

Declarations below are relative to
`OpenCausalScienceAnalysis.Papers.KwakEtAl2024.StateConditionedMCTS`.
[Lean module](../../analysis/OpenCausalScienceAnalysis/Papers/KwakEtAl2024/StateConditionedMCTS.lean)

## Behavior support

Definition 2.1 compares conditionals only at assignments with positive
probability. At a fixed state, `supported_kernel_csi_iff_fiber_agreement`
identifies its finite-kernel form in Eqs. (5)–(6) with equality of the
successor laws for supported completions of each abstract action.
`kernel_factors_with_full_support` obtains the factorization on every
completion when the behavior distribution has full action support.

In `example_supported_csi`, behavior never chooses one value of the
dropped Boolean coordinate. The successor equals that coordinate, so
`example_no_exact_abstract_transition` shows the kept coordinate alone
cannot determine the successor on the full action space. With both
completions legal, Eq. (11) gives mean successor reward `1/2` for every
normalized abstract visit distribution, whereas a full action attains
`1`. The calculation is `example_uniform_lift_loses_reward`.

## Search and value identities

On a finite rectangular action space, `marginal_preserves_total_mass`
and `marginal_uniformLift` verify that prior marginalization preserves
mass and recovers the abstract distribution after uniform completion
(Eqs. (10)–(11)). `full_branch_count` gives the product of the dropped
cardinalities in the branching-factor comparison of §3.3.

`puct_agrees_for_singleton_fibers` checks equality of Eqs. (1) and (9)
when each fiber contains one action and the value estimates and
exploration coefficient match. `puct_pooling_can_reverse_selection`
exhibits a different maximizing fiber at a fixed search snapshot
when priors and visits are pooled.

With state rewards as in §2.1, `optimal_value_preserved` gives equality
of finite-horizon Bellman values for an onto, state-dependent action
projection when the transition factors exactly through it.
`optimal_kernel_value_preserved` gives the finite stochastic analogue.
These statements address exact transitions, finite search-node
calculations, and finite-horizon values. Learned-mask accuracy and
empirical sample efficiency have a separate experimental scope.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | UAI 2024, PMLR 244 | Source comparison of Definition 2.1 and §3.3 | `gpt-6.3-astra` | `persistent` | Independence on the behavior support does not constrain rewards for the unobserved action combinations in the finite example. |
