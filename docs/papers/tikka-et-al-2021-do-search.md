# Tikka, Hyttinen and Karvanen (2021), do-search

<!-- topic: Identification -->

[Paper index](../paper-checks.md) · [Journal of Statistical Software 99(5), published text and replication materials](https://doi.org/10.18637/jss.v099.i05)

## Derivation steps and the scope of failure

[Derivation.lean](../../OpenCausalScience/Papers/TikkaEtAl2021/Derivation.lean) checks a proposed step against Table 2. It covers removing observations (1−), exchanging observations for actions (2+), marginalization (4), conditioning (5), and chain multiplication (6+). The graphical rules check mixed-graph separation after cutting incoming arrowheads at existing actions and, for 2+, outgoing arrows from the exchanged variables. `derivation_sound` composes these steps in any probability semantics where each checked local rule preserves validity on supported cells.

The source's Algorithm 2 searches for a derivation. Its Theorem 2 guarantees soundness and termination for the listed rules. Formal verification here covers the steps and their composition. Semantic proofs for each rule on all supported semi-Markovian models, search completeness and the missingness extensions remain open. A rejected step gives no general judgement about identifiability.

## Figure 8

[Figure8.lean](../../OpenCausalScience/Papers/TikkaEtAl2021/Figure8.lean) replays the printed graph and source roles $P(X,Y,Z\mid S),P(Y,Z\mid do(X),T)$. The checked steps produce $P(Y\mid do(X))$ by obtaining the experimental response at fixed $Z$, obtaining the target mediator distribution from the selected observational data, chaining the kernels, and marginalizing $Z$. The replay also checks that $T$ cannot be removed from the experimental input before conditioning on $Z$. Evaluation of the resulting formula requires supported source cells at the given $S,T$ settings.
