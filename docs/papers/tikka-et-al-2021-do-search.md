# Tikka, Hyttinen and Karvanen (2021), do-search

<!-- topic: Identification -->

[Paper index](../paper-checks.md) · [Journal of Statistical Software 99(5), published text and replication materials](https://doi.org/10.18637/jss.v099.i05)

## Derivation steps and the scope of failure

[Derivation.lean](../../OpenCausalScience/Papers/TikkaEtAl2021/Derivation.lean) checks a proposed step against Table 2. It covers removing observations (1−), exchanging observations for actions (2+), marginalization (4), conditioning (5), and chain multiplication (6+). The graphical rules check mixed-graph separation after cutting incoming arrowheads at existing actions and, for 2+, outgoing arrows from the exchanged variables. `derivation_sound` composes these steps in any probability semantics where each checked local rule preserves validity on supported cells.

The source's Algorithm 2 searches for a derivation. Its Theorem 2 guarantees soundness and termination for the listed rules. Formal verification here covers the steps and their composition. Semantic proofs for each rule on all supported semi-Markovian models, search completeness and the missingness extensions remain open. A rejected step gives no general judgement about identifiability.

## Figure 8

[Figure8.lean](../../OpenCausalScience/Papers/TikkaEtAl2021/Figure8.lean) replays the printed graph and source roles $P(X,Y,Z\mid S),P(Y,Z\mid do(X),T)$. The checked steps produce $P(Y\mid do(X))$ by obtaining the experimental response at fixed $Z$, obtaining the target mediator distribution from the selected observational data, chaining the kernels, and marginalizing $Z$. The replay also checks that $T$ cannot be removed from the experimental input before conditioning on $Z$. Evaluation of the resulting formula requires supported source cells at the given $S,T$ settings.

## Review history

Reviewed proceedings or journal PDF SHA-256 `01dbf0a167de9a0bb94d2b8752b509da8fbcf2b8b475897b0f51b43e6deaee9e`.

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-18 | [JSS 99(5)](https://doi.org/10.18637/jss.v099.i05) | Source and derivation review for Table 2 rules 1−, 2+, 4, 5, 6+ and Figure 8. | `gpt-6.2-sol` | `ultra` | [Figure 8](#figure-8) |
| 2027-01-01 | Journal of Statistical Software 99(5), 2021 | Source comparison of Table 2, Algorithm 2, Theorem 2 and Figure 8 | `gpt-6.3-astra` | `persistent` | The paper gives termination and soundness. The derivation checker covers listed steps and their composition given local validity. |
