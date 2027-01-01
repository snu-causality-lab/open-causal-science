# Jung, Tian and Bareinboim (2024), Tian-to-UCA

<!-- topic: Adjustment -->

Algorithm 1 and Proposition 1 group the conditionals of Tian's adjustment
in Eq. (4) into consecutive UCA factors. A factor can read the sampled
treatment value or the fixed intervention value. The treatment has no
child in its bidirected district, the variable order is topological,
and the single outcome comes last in the supported CGA contract.
[NeurIPS 2024, §2 and Appendix D.1](https://proceedings.neurips.cc/paper_files/paper/2024/file/0c4bc137edaf0eb7f66a87275a8be706-Paper-Conference.pdf)

## Corrected grouping

[TianToUCA.lean](../../OpenCausalScience/Papers/JungTianBareinboim2024/TianToUCA.lean)
implements grouping of consecutive sampled/fixed factors. The prefix
through treatment is sampled, then each non-outcome vertex is labeled
by its district membership and the outcome factor is emitted separately.
`compile_preserves_factors` preserves the order and treatment argument
of every factor. `compile_preserves_cell` proves equality of the two
rational products for each assignment, given supplied conditional cells.

On the front-door example, the initial block combines a predecessor
outside the district with treatment inside it. The membership test of
lines 4–5, applied to that entire block, asks for an inside-district run
when the next unprocessed vertex is outside it. The corrected compiler
chooses the run from the next vertex. Line 8's `i` is one past the
last pre-outcome block, so the block count is `i - 1`. Lean reproduces
the front-door and Verma block layouts. Collapse to a joint conditional
in each block uses the supported conditional chain rule. Deriving the
identifying functional from the graph and the paper's estimation
guarantees are separate from this compiler theorem.
[CGA contract fixture](https://github.com/snu-causality-lab/cga/blob/61cc073a94cba296da1a539e0325eec16d5e355c/tests/fixtures/papers/jung_tian_bareinboim_2024_tian_uca.json)

The [Tian–Pearl Q-decomposition](tian-pearl-2003-q-decomposition.md)
concerns district kernels, whereas the UCA grouping rewrites the
conditional factors of the specified Eq. (4) functional.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | NeurIPS 2024 | Source comparison of Algorithm 1, Proposition 1 and Appendix D.1 | `gpt-6.3-astra` | `persistent` | The printed grouping test reads the preceding block. The local construction chooses the run from the next unprocessed vertex. |
