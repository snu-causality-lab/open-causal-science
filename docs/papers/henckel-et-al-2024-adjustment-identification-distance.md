# Henckel, Würtzen and Weichwald (2024), parent adjustment identification distance

<!-- topic: Adjustment -->

[Paper index](../paper-checks.md)

The DAG parent strategy selects the marginal when the outcome is a parent of the treatment. For every other outcome it adjusts for the guessed parents, including the empty set. The verifier checks each resulting formula in the true graph. Definition 5 counts failures over ordered distinct treatment and outcome pairs. [UAI 2024 publication](https://proceedings.mlr.press/v244/henckel24a.html) · [Example 2](https://raw.githubusercontent.com/mlresearch/v244/main/assets/henckel24a/henckel24a.pdf#page=3) · [Algorithm 1 and Definition 5](https://raw.githubusercontent.com/mlresearch/v244/main/assets/henckel24a/henckel24a.pdf#page=4)

[ParentAID.lean](../../OpenCausalScience/Papers/HenckelEtAl2024/ParentAID.lean) replays the two-vertex CGA regression with truth `Y → X` and an empty guess. `empty_guess_parent_aid` checks that the formula for `do(X)` on `Y` uses empty adjustment and fails. The arrow remains an active back-door connection. The query with treatment `Y` and outcome `X` passes because its proper back-door graph deletes the arrow. The ordered failure list is exactly `[(X,Y)]` and the count is one. The graph check reuses the [DAG adjustment criterion operations](perkovic-et-al-2018-dag-adjustment.md) and the OCS d-separation checker. [Appendix D.4.1, calculation for DAGs](https://raw.githubusercontent.com/mlresearch/v244/main/assets/henckel24a/henckel24a.pdf#page=25)

`positive_binary_witness` checks a normalized, positive observational law with a fair root `Y` and `P(X = y | Y = y) = 3/4` at both root values. The guessed conditional gives `P(Y = 1 | X = 1) = 3/4`. Truncating the factor of `X` gives `P(Y = 1 | do(X = 1)) = 1/2`. The check covers this DAG fixture and its finite probability witness. The general DAG and CPDAG distance algorithms and their running times are outside this replay.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | UAI 2024, PMLR 244 | Source comparison of Example 2, Algorithm 1 and Definition 5 | `gpt-6.3-astra` | `persistent` | The parent strategy returns the marginal for a parent outcome. The distance counts ordered pairs of distinct vertices. |
