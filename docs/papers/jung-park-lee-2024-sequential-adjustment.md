# Jung, Park and Lee (2024), sequential adjustment correction

<!-- topic: Adjustment -->
<!-- index-anchor: jung-park-and-lee-2024-sequential-adjustment-correction -->

[Paper index](../paper-checks.md)

> **Proposed AI correction** · [Definition 7, forbidden descendants](#the-stagewise-forbidden-set) · The revised stagewise graph admits an adjustment on the example chain that the published definition excludes.

The [proposed revision](https://www.sanghacklee.me/ai-corrected/SAC_AI_corrected_2026-10-25.pdf) is unofficial. The [publications page](https://www.sanghacklee.me/publications/) lists author review as pending.

## The stagewise forbidden set

The proceedings' Definition 7 and the October 25, 2026 revision use different graphs for forbidden descendants. In the corrected Section 4 example `X₁ → Z → X₂ → Y`, block `{Z}` is admissible at stage 1. The published condition forbids `Z`. Removing incoming arrows into `X₂` leaves the corrected first-stage forbidden set empty. The corrected PDF has SHA-256 `e5f0a7a415aeff87f56bb4482cdbfe33800f3efd3e15a30649ac5c7980ae737c`. [Proceedings](https://proceedings.neurips.cc/paper_files/paper/2024/hash/233ff375b9795cd890f78a1f64459b8d-Abstract-Conference.html) · [Corrected version, pp. 7 and 10](https://www.sanghacklee.me/ai-corrected/SAC_AI_corrected_2026-10-25.pdf)

[SequentialAdjustment.lean](../../OpenCausalScience/Papers/JungEtAl2024/SequentialAdjustment.lean) checks rejection by the published rule and acceptance at both stages of the corrected rule. It proves the example's adjustment identity for normalized rational kernels under the chain factorization and checks both pruning examples in Section 4.1. The general graph lemma shows a forbidden descendant in the intervened DAG is still forbidden in the original DAG for a singleton treatment and outcome. The general finite rational formula now follows from the sequential stage equations, which are derived from exchangeability and consistency under the stated alignment and support conditions. Graphical sufficiency, necessity and finder correctness remain open here. [Sequential formula](../../OpenCausalScience/Papers/JungEtAl2024/SequentialFormula.lean)

The public [minSAC implementation at `a6d726e`](https://github.com/snu-causality-lab/minSAC/tree/a6d726e274e1ede25666f9655fff927722f6582d) accepts `({Z}, ∅)` on the Section 4 chain. On the second four-node example, it rejects `(∅, ∅)` and constructs `(∅, {C})`. These are replays of the two finite inputs in the corrected paper.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-19 | [NeurIPS 2024 proceedings and author correction dated 2026-10-25](https://doi.org/10.52202/079017-0624) | Definition 7, Equation (11), Algorithm 1, Definition 9 and Lemma S.2. Checked the future-clamped chain, the corrected one-treatment example and the staged proof premises. | `gpt-6.2-sol` | `ultra` | [Paper record](jung-park-lee-2024-sequential-adjustment.md) |
| 2027-01-01 | NeurIPS 2024 and 2026-10-25 proposal | Source comparison of Definition 7 and the four-node chain | `gpt-6.3-astra` | `persistent` | **Corrected.** The modified forbidden set is in an unofficial AI-assisted proposal awaiting author review. The two versions differ on Z. |
