# Notation for causal graphs

Use these guides to match a paper's symbols and graph assumptions to the corresponding Lean statement or CGA contract.

- [Adjustment](adjustment.md) covers validity, forbidden sets, and the different O-sets.
- [Identification in a fixed graph](identification.md) covers joint and conditional effects, c-factors, and exact-query hedges.
- [PAGs, MAGs, and equivalence classes](pag-and-equivalence.md) covers endpoint marks, possible ancestry, and identification across a class.

The [paper companions](../paper-checks.md) record exact statements, checked examples, and open proof obligations. The [CGA proof map](../cga.md) connects individual software operations to the relevant results and replays.

## Graph operations

| Operation | What changes | Source |
| --- | --- | --- |
| Pearl's $G_{\overline X}$ or $G_{\underline X}$ | Delete all incoming or outgoing arrows, respectively, at $X$ in the source DAG calculus. | [Pearl (1995), §4.1](https://proceedings.mlr.press/r0/pearl95a.html) |
| Proper back-door graph $G^{\mathrm{pbd}}_{XY}$ | Delete only the visible first edges of proper possibly directed paths from $X$ to $Y$. Perković et al. allow only the first vertex of such a path to belong to $X$. | [Perković et al. (2018), Definition 6](https://jmlr.org/papers/volume18/16-319/16-319.pdf#page=10) |
| Zhang's MAG or PAG lower manipulation | Delete visible outgoing directed edges and replace invisible outgoing directed edges with bidirected edges. In the PAG the test uses definite visibility. Upper manipulation removes edges into the designated set. | [Zhang (2008), Definition 11](https://www.jmlr.org/papers/volume9/zhang08a/zhang08a.pdf#page=13) · [Definition 15](https://www.jmlr.org/papers/volume9/zhang08a/zhang08a.pdf#page=16) |
| Vertex-induced subgraph $G_A$ or $P_A$ | Retain vertices in $A$ and edges with both endpoints in $A$. | [R-86, §2](https://causalai.net/r86.pdf#page=3) |

Read the rule's subscript together with its graph type. For example, R-86's Theorem 1 computes the possible ancestors for Rule 3 in the induced $P_{V\setminus W}$, while its Proposition 1 uses the upper-manipulated $P_{\overline W}$. [R-86, Proposition 1](https://causalai.net/r86.pdf#page=4) · [Theorem 1](https://causalai.net/r86.pdf#page=5)

The argument of a low-level relation can also change its meaning. The [parent-set comparison](identification.md#queries-factors-and-graphs) shows three results on the same graph for a union of individual parents, a set that includes its own vertices, and a set of external parents.
