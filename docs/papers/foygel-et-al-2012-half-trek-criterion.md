# Foygel, Draisma and Drton (2012), the half-trek criterion

<!-- topic: Linear graphical models -->

[Original paper, Examples 1–2 and Figure 1](https://arxiv.org/abs/1107.5552)

The [Lean companion](../../OpenCausalScience/Papers/FoygelEtAl2012/InstrumentalVariable.lean)
uses the centered instrumental-variable model of Example 1. The instrument
has zero covariance with both downstream error terms. The errors at the
treatment and outcome can be correlated.

`example1_coefficients` proves the two coefficient ratios in Example 2 over
rational-valued linear moments. It assumes that the instrument’s variance and
its covariance with the treatment are nonzero. The proof uses linearity of
covariance in the second argument and the structural equations.

## Half-trek criterion

The sections below follow arXiv:1107.5552v2, the reprint of *Annals of Statistics*
40(3), 1682–1713, DOI 10.1214/12-AOS1012; page numbers are those of the reprint.
Half-treks are defined on p. 8, Definition 4 and Theorem 1 are on p. 9, Theorem 2
and the classes HTC-identifiable, HTC-infinite-to-one and HTC-inconclusive are on
p. 10, and Proposition 1 is on p. 11.
[Half-treks, p. 8](https://arxiv.org/pdf/1107.5552v2#page=8) ·
[Definition 4 and Theorem 1, p. 9](https://arxiv.org/pdf/1107.5552v2#page=9) ·
[Theorem 2, p. 10](https://arxiv.org/pdf/1107.5552v2#page=10) ·
[Proposition 1, p. 11](https://arxiv.org/pdf/1107.5552v2#page=11)

[HalfTrekCriterion.lean](../../OpenCausalScience/Papers/FoygelEtAl2012/HalfTrekCriterion.lean)
states the graph conditions on a finite OCS `MixedGraph`, where `u → v` and
`u ↔ v` may join the same pair and directed cycles are allowed. Paths may
repeat nodes, as in the source. `HalfTrek G y k right` is a directed path from
`y` to `k`, or `y ↔ z` followed by a directed path from `z` to `k`, with right
side `right`. A `HalfTrekSystem` assigns to each parent `k` of `v` a source in
`Y` and a half-trek. The sources are distinct and form `Y`, and the right sides
are pairwise disjoint. Since the left side of a half-trek is its source, this is
a system of half-treks with no sided intersection from `Y` to
$\mathrm{pa}(v)$. `SatisfiesHTC` is Definition 4 and `InHtr G v w` is
$w \in \mathrm{htr}(v)$.

`HTCIdentifiable` is the condition of Theorem 1, with the total order given by a
rank function. A rank with $\mathrm{rank}(w) < \mathrm{rank}(v)$ for
$w \in Y_v \cap \mathrm{htr}(v)$ exists exactly when the source's total order
exists. `HTCInfiniteToOne` is the condition of Theorem 2, and `HTCInconclusive`
says that neither holds. These are graph conditions. The conclusions of Theorems 1
and 2, rational identifiability and a generically infinite-to-one parametrization,
are not formalized.

General theorems:

- `htr_of_mem`: if $w$ belongs to a set satisfying the half-trek criterion with
  respect to $v$, then $v \in \mathrm{htr}(w)$.
- `not_infiniteToOne_of_identifiable`: no graph satisfies both conditions. A family
  for Theorem 1 cannot contain a pair $v \in Y_w$, $w \in Y_v$, since
  `htr_of_mem` would force $v \prec w \prec v$.
- `identifiable_of_simple_acyclic`: Proposition 1, with acyclicity given by a rank
  that increases along directed edges.
- `not_satisfiesHTC_of_parents`: if $v$ has more parents than there are nodes
  outside $\{v\} \cup \mathrm{sib}(v)$, no set satisfies the criterion.
- `not_identifiable_of_cover` and `cover_of_outside`: the condition of Theorem 1
  fails if some nonempty set $S$ meets $Y_v \cap \mathrm{htr}(v)$ for every $v \in S$
  and every admissible $Y_v$, since no node of $S$ can come first. This holds when
  each $v \in S$ has a parent and every node outside $\{v\} \cup \mathrm{sib}(v)$
  lies in $S \cap \mathrm{htr}(v)$.
- `halfTrek_source` and `halfTrek_target` rule out half-treks with sets closed
  under parents or children.
- `isRoute_sound` and `isHalfTrek_sound` check given half-treks.
  `satisfiesHTC_of_witness`, `not_infiniteToOne_of_family` and
  `not_identifiable_of_witness` turn decidable descriptions of explicit families
  and covers into the three graph conditions.

## The positive flow test and search order

[PositiveSearch.lean](../../OpenCausalScience/Papers/FoygelEtAl2012/PositiveSearch.lean)
checks the integral walk formulation of the per-vertex network in Theorem 6.
`positive_path_iff` decodes a walk from an allowed left node to a parent
on the right. `positive_flow_iff` proves that internally disjoint walks
covering every parent exist exactly when an allowed half-trek system exists.
`can_solve_of_parentless` handles the empty system, and
`instrument_outcome_positive_flow` checks the outcome step of Example 1.

The order argument of Theorem 7 uses Algorithm 1's allowed set.
`htc_of_complete_search` combines the local systems in a completed order.
`not_htc_of_stalled_search` rules out any valid order when some vertex
remains unsolved and no unsolved vertex admits a local system. A complete
order would supply an allowed system at its earliest unsolved position.
[§6.1](https://arxiv.org/pdf/1107.5552v2#page=17) · [Theorem 6](https://arxiv.org/pdf/1107.5552v2#page=18) · [Theorem 7 and Algorithm 1](https://arxiv.org/pdf/1107.5552v2#page=19)

## The flow test of Theorem 8

Section 6.2 builds a network $G_{\mathrm{flow}}$ and Theorem 8 states that a graph
is HTC-infinite-to-one exactly when its maximum flow is smaller than
$|D| = \sum_v |\mathrm{pa}(v)|$.
[§6.2, pp. 19–20](https://arxiv.org/pdf/1107.5552v2#page=19) ·
[Theorem 8, p. 21](https://arxiv.org/pdf/1107.5552v2#page=21)

[MaxFlow.lean](../../OpenCausalScience/Papers/FoygelEtAl2012/MaxFlow.lean) encodes
the network with internal nodes $L\{v, w\}$ and $R_v(w)$ (`FlowNode`). `fromSource`,
`flowEdge` and `toSink` are edges (a) to (d) of §6.2. Internal nodes have capacity
one, so an integral flow of size $k$ is `FlowOfSize G k`: $k$ source-to-sink paths
with pairwise disjoint internal nodes. `edgeCount G` is $|D|$.

- `flow_of_family` sends the half-trek from $y \in Y_v$ to the path through
  $L\{v, y\}$ and the copy $R_v(\cdot)$, as in the paragraph before Theorem 8.
  `flowPath_decode` shows that every path has this form, and `family_of_flow`
  rebuilds a family from $|D|$ disjoint paths.
- `infiniteToOne_iff_no_flow`: Theorem 8 for integral flows. A graph is
  HTC-infinite-to-one exactly when $G_{\mathrm{flow}}$ has no $|D|$ paths with
  disjoint internal nodes.
- `flow_le_edgeCount`: no flow exceeds $|D|$. `flow_le_of_cut` bounds a flow by any
  set of internal nodes that meets every path, and `blocks_of_witness` checks such
  a set by a closed reachable set.

The step from real-valued flows to disjoint paths uses the integrality theorem and
path decomposition of Ford and Fulkerson, which the source cites and Lean does not
formalize. The complexity bounds and correspondence with an executable
residual-flow solver remain open.

## Negative, inconclusive and positive conditions

HTC-infinite-to-one is a negative condition: by Theorem 2 it implies that the
parametrization is generically infinite-to-one. A graph that fails it, which by
Theorem 8 means that $G_{\mathrm{flow}}$ reaches $|D|$, is not thereby
identifiable. It is HTC-identifiable or HTC-inconclusive, and both cases occur.
Example 7 states that the HTC-inconclusive graphs (b) and (d) of Figure 4 are
generically infinite-to-one, so a flow of size $|D|$ does not rule out a generically
infinite-to-one graph. The Lean results do not decide any graph's identifiability; they
place graphs in the classes of the source.

The source compares the half-trek criterion with other positive criteria. The weak
half-trek criterion of Theorem 3 (p. 12) proves exactly the same graphs identifiable
or infinite-to-one. For acyclic graphs, HTC-identifiability subsumes the G-criterion of
Theorem 4 (Theorem 5, p. 13). For an acyclic graph, Theorem 9 reduces rational
identifiability to the mixed components of Section 8, and Theorem 1 applied to the
components can succeed where it fails on the whole graph (Proposition 4, p. 25).
None of these is formalized; `HTCIdentifiable` is only the condition of Theorem 1.

## Figures 2 and 4

[Examples.lean](../../OpenCausalScience/Papers/FoygelEtAl2012/Examples.lean) checks
the published graphs by `decide` on explicit half-treks, families and cuts. Node $k$
of a figure is `vk`.
[Example 5, p. 10](https://arxiv.org/pdf/1107.5552v2#page=10) ·
[Example 7, p. 14](https://arxiv.org/pdf/1107.5552v2#page=14) ·
[Figure 4, p. 15](https://arxiv.org/pdf/1107.5552v2#page=15)

- `Figure2.identifiable`: Example 5, with $Y_1 = \emptyset$, $Y_2 = \{5\}$,
  $Y_3 = Y_4 = \{2\}$, $Y_5 = \{3\}$ and the order $3 \prec 5 \prec 2 \prec 4$.
  `Figure2.two_not_in_htr_three` shows $2 \notin \mathrm{htr}(3)$, the one pair
  against the order.
- `figure4_classes`: Example 7. Graphs (a) and (c) are HTC-infinite-to-one, and (b)
  and (d) are HTC-inconclusive. In (a), `Figure4a.three_contains_five` and
  `Figure4a.five_contains_three` force $5 \in Y_3$ and $3 \in Y_5$. In (c),
  `Figure4c.no_set` shows that node 1 has four parents but only three admissible
  sources. For (b) and (d), explicit families refute the condition of Theorem 2
  (`Figure4b.not_infiniteToOne`, `Figure4d.not_infiniteToOne`). Covers refute the
  condition of Theorem 1: $\{2, 3, 4, 5\}$ with the half-treks $v \leftrightarrow 1 \to w$
  in (b), and all nodes along the directed cycle $1 \to 4 \to 5 \to 2 \to 3 \to 1$
  in (d).
- `figure4_flows`: the flow test agrees. Cuts of size 7 and 5 bound the flows of
  (a) and (c) below $|D| = 8$ and $|D| = 6$ (`Figure4a.flow_le_seven`,
  `Figure4c.flow_le_five`). The families of (b) and (d) give flows of size
  $|D| = 6$ and $|D| = 9$.

## Open

Not formalized: the algebraic conclusions of Theorems 1, 2 and 3; recovery of
$\Lambda$ and of the full error covariance matrix; the claim of Example 7 that all
four graphs of Figure 4 are generically infinite-to-one; Proposition 2; the
G-criterion; graph decomposition; and solver correctness and complexity
for the flow algorithms in §6. The per-target walks and the ordering step
have the graphical scope described above.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | Ann. Statist. 40 (2012), arXiv 1107.5552v2 | Source comparison of Examples 1–2, Theorems 1–2 and 6–8 | `gpt-6.3-astra` | `persistent` | **Corrected.** The positive half-trek and negative flow tests have different conclusions. Failure of the positive search can be inconclusive. Theorems 6 and 7 are on PDF pp. 18–19. |
