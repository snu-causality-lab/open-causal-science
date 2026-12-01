# Solus, Wang and Uhler (2021), greedy permutation-based causal inference

<!-- topic: Discovery -->

[Paper index](../paper-checks.md)

The [published Biometrika article](https://doi.org/10.1093/biomet/asaa104) distinguishes edge and triangle search assumptions. The [Lean companion](../../OpenCausalScience/Papers/SolusEtAl2021/Figure10.lean) checks the four-vertex example from Appendix B.5 and Figure 10 of the [authors' complete version](https://arxiv.org/pdf/1702.03530v4#page=27). It uses the three listed conditional independences as an exact symmetric oracle.

The order DAGs come from the shared oracle construction. The covered-reversal test and the bounded improvement search come from the [GRaSP companion](lam-et-al-2022-grasp.md). From order 1423, every permitted covered reversal and linear extension stays within a closed set of three five-arrow DAGs. The covered arrow from 4 to 2 in the DAG for order 4123 leads to a DAG represented by order 2413 under the explicit linear-extension check. The order 2143 printed in arXiv v4 gives six arrows under the same oracle. The minimum over the 24 orders has four arrows, and the minimizing DAGs share their skeleton and unshielded colliders. Every order above that minimum admits an improvement in at most five adjacent-transposition steps with a constant arrow count until the last step. The adjacent-transposition search considers all orders representing the current DAG.

The checked scope is the oracle and the two stated finite move relations. A probability law realizing the exact oracle and the general associahedron and consistency results remain separate.
