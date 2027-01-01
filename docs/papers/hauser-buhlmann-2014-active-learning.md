# Hauser and Bühlmann (2014), two optimal strategies for active learning

<!-- topic: Experimental design -->

[Paper index](../paper-checks.md)

> **Verified discrepancy** · [Figure 3(c), second score row](#optsingle-and-figure-3) · The printed row overcounts remaining lines by one for every candidate vertex.
> **Verified discrepancy** · [Binary coloring construction](#sufficiency-and-the-binary-coloring-construction) · For ω(G) = 4 the largest color has three binary digits, not ⌈log₂ ω(G)⌉ = 2; the two lowest digits still give valid targets.

The paper represents an interventional Markov equivalence class by its $\mathcal{I}$-essential graph $\mathcal{E}_{\mathcal{I}}(D)$. An undirected edge of this graph joins two vertices whose arrow has different orientations in different DAGs of the class. Corollary 2 states that $k = \lceil \log_2 \omega(G) \rceil$ additional intervention targets are sufficient, and in the worst case necessary, to make every DAG in the class of an $\mathcal{I}$-essential graph $G$ fully identifiable. Here $\omega(G)$ is the size of the largest clique of undirected edges. This record follows the published *International Journal of Approximate Reasoning* article, volume 55, pp. 926–939. [Journal PDF and Corollary 2, p. 932](https://people.math.ethz.ch/~peterbu/Files/Manuscripts/active-learning.pdf#page=7)

## Representation

[Corollary2.lean](../../OpenCausalScience/Papers/HauserBuhlmann2014/Corollary2.lean) uses the finite labelled DAGs and lists of perfect-intervention targets of the [Hauser and Bühlmann (2012) record](hauser-buhlmann-2012-interventional-equivalence.md). Two DAGs are equivalent when their graphical d-connections agree after the arrows into each target are cut. For a conservative family, `equivalent_iff_signature_and_cut_skeletons` is Theorem 1 in this graphical form. `Line targets D u v` says that one DAG of the class has $u \to v$ and another has $v \to u$, so the lines are the undirected edges of $\mathcal{E}_{\mathcal{I}}(D)$. `Identified targets D` says that every DAG of the class has the arrows of $D$, that is, $\mathcal{E}_{\mathcal{I}}(D) = D$. `IdentifiesClass targets D J` is the conclusion of Corollary 2 for added targets $J_1, \dots, J_k$: $\mathcal{E}_{\mathcal{I} \cup \{J_1, \dots, J_k\}}(D') = D'$ for every $D'$ in the class of $D$. A target is a membership function `Fin n → Bool`, so a family of added targets has the type of the experiments in the [Hyttinen, Eberhardt and Hoyer (2013) record](hyttinen-eberhardt-hoyer-2013-experiment-selection.md). [Theorem 1, p. 928](https://people.math.ethz.ch/~peterbu/Files/Manuscripts/active-learning.pdf#page=3)

## Sufficiency and the binary coloring construction

`identifies_of_separates_lines` proves sufficiency for added targets that separate every line, that is, for every line some added target contains exactly one endpoint. Arrows of $\mathcal{E}_{\mathcal{I}}(D)$ keep their orientation in every equivalent DAG, and a separating target orients the line through its cut skeleton. `line_not_separated` is condition (iv) of Theorem 2: no target of a conservative family separates the endpoints of a line. `identified_iff_no_line` proves the remark before Corollary 2 that the class has a single DAG exactly when the essential graph has no undirected edge. [Theorem 2, p. 936](https://people.math.ethz.ch/~peterbu/Files/Manuscripts/active-learning.pdf#page=11)

After Corollary 2, the paper colors each chain component properly with colors $1, \dots, \omega(G)$ and puts into $I_j$ the vertices whose color has a 1 in the $j$-th binary position. `identifies_of_coloring_from_one` proves that the $\lceil \log_2 \omega \rceil$ lowest positions identify every DAG of the class whenever the endpoints of each line have different colors. `identifies_of_coloring` is the version with colors $0, \dots, 2^k - 1$. The paper justifies the count by saying that the binary representation of $\omega(G)$ has length $\lceil \log_2 \omega(G) \rceil$, which fails when $\omega(G)$ is a power of two. The count is still right: the colors $1, \dots, \omega(G)$ are at most $2^k$ consecutive integers, and the $k$ lowest binary digits of such integers differ (`bitDesign_separates`). For Figure 4, `largest_color_length` checks that the largest color 4 has three binary digits and that vertex 5, which has color 4, lies in neither of the two targets. [Binary coloring construction, p. 932](https://people.math.ethz.ch/~peterbu/Files/Manuscripts/active-learning.pdf#page=7)

## Worst-case necessity

`not_identified_of_covered` reverses a covered arrow whose endpoints no target separates. The reversed DAG has the same observational d-connections, by the covered reversal of [Chickering (1995)](chickering-1995-covered-reversals.md), and the same cut skeletons, so the original DAG is not identified. `not_identifies_of_large_clique` applies this to an $m$-vertex clique of undirected edges with $2^k < m$. By the counting bound behind Eq. (1) of Hyttinen et al., two vertices of the clique belong to exactly the same added targets, and a DAG of the class in which their arrow is covered stays unidentified.

`identifies_iff_ceilLog2_le` combines both directions: $k$ added targets can identify the class exactly when $\lceil \log_2 \omega \rceil \le k$. It assumes

- a coloring with $\omega$ colors that gives the endpoints of every line different colors, and
- $\omega$ vertices joined pairwise by lines such that, for each ordered pair of them, some DAG of the class has a covered arrow from the first to the second.

In the paper's setting, the coloring comes from the chordal chain components, whose clique and chromatic numbers coincide (Corollary 1 and Proposition 3). The covered arrows come from orienting a chain component along a LexBFS ordering that starts with the two chosen vertices (Proposition 1 and the remarks before it, with Propositions 15 and 16 of the 2012 paper), together with condition (iii) of Theorem 2 for parents outside the component. Lean takes both facts as hypotheses for a general essential graph. The necessity concerns families of targets fixed in advance. [Propositions 1–3 and Corollary 1, pp. 929–930](https://people.math.ethz.ch/~peterbu/Files/Manuscripts/active-learning.pdf#page=5)

## The complete graph

[CompleteGraph.lean](../../OpenCausalScience/Papers/HauserBuhlmann2014/CompleteGraph.lean) proves every hypothesis for the complete undirected essential graph on $n$ vertices under observational data, where $\omega = n$. Every edge is a line (`complete_line`), and placing two vertices first makes the arrow between them covered (`pairFirst_covered`). `complete_identifies_iff_ceilLog2_le` therefore gives exactly $\lceil \log_2 n \rceil$ targets. `complete_identifies_iff_separatingSystem` shows that added targets identify this class exactly when they form a separating system, and `identifies_every_dag_iff_separatingSystem` extends the statement to all DAGs on $n$ vertices. This is a graph-level form of the result of Eberhardt (2007) quoted by Hyttinen et al., with the observational regime in the role of their covariance condition.

## Figure 4

[Figure4.lean](../../OpenCausalScience/Papers/HauserBuhlmann2014/Figure4.lean) checks the five-vertex example with the source labels 1–5. The observational essential graph has the line 1 — 2 and the six lines among $\{2, 3, 4, 5\}$, so $\omega = 4$. `optUnb_targets_identify` proves that the OptUnb targets $\{1, 2, 3\}$ and $\{1, 3, 4\}$ identify every DAG of the class. After the first target, `first_step_lines` and `first_step_only_lines` show that the lines are exactly 1 — 2, 2 — 3 and 4 — 5, as in the second row of Figure 4(c). The coloring 1, 2, 1, 3, 4 shown in the figure gives the binary targets $\{1, 3, 4\}$ and $\{2, 4\}$ (`binary_targets_eq`, `binary_targets_identify`). The colors 0, 1, 0, 2, 3 give $\{2, 5\}$ and $\{4, 5\}$, the alternative targets named on p. 9 (`shifted_targets_eq`, `shifted_targets_identify`). `target_count` applies `identifies_iff_ceilLog2_le` with every hypothesis checked: two added targets are necessary and sufficient. [Figure 4, p. 932](https://people.math.ethz.ch/~peterbu/Files/Manuscripts/active-learning.pdf#page=7) · [Alternative targets, p. 933](https://people.math.ethz.ch/~peterbu/Files/Manuscripts/active-learning.pdf#page=8)

## OptSingle and Figure 3

Equation (1) minimizes the worst-case **number of remaining undirected edges**
over possible true DAGs after a single-vertex experiment. Equation (2)
minimizes the worst-case **unoriented clique number** after an experiment
whose target may contain several vertices. Algorithm 2 scans vertices by
label and keeps the first minimizer. Proposition 4 returns the empty
selection if the current graph has no line. [Eq. (1), p. 928](https://people.math.ethz.ch/~peterbu/Files/Manuscripts/active-learning.pdf#page=3) ·
[Proposition 4, p. 930](https://people.math.ethz.ch/~peterbu/Files/Manuscripts/active-learning.pdf#page=5) · [Algorithm 2, p. 931](https://people.math.ethz.ch/~peterbu/Files/Manuscripts/active-learning.pdf#page=6)

[OptSingle.lean](../../OpenCausalScience/Papers/HauserBuhlmann2014/OptSingle.lean)
proves the graphical form of Lemma 2. In a conservative intervention class,
two members that agree on which undirected neighbors are parents of the
target remain equivalent after adding the singleton
(`equivalent_append_singleton_of_line_parents`). For the same observational
skeleton, the singleton cut skeleton itself determines the parent column
(`singleton_cut_skeleton_iff_parents`). The max over a list of representatives
equals the max over the full score list if the representatives are in the
full list and represent all its scores (`worst_eq_of_representatives`).
[Proof of Lemma 2 and Proposition 4, pp. 937–938](https://people.math.ethz.ch/~peterbu/Files/Manuscripts/active-learning.pdf#page=12)

[Figure3.lean](../../OpenCausalScience/Papers/HauserBuhlmann2014/Figure3.lean)
checks this minimax objective on the nine-vertex tree. Its observational
class consists of the nine orientations away from a root. With no
unshielded collider, each vertex in the tree has at most one parent.
There are eight arrows, so exactly one vertex has no parent and the
orientation of every edge is away from it. The replay uses these nine
representatives. For each candidate target, it groups possible true roots
by incoming neighbors and counts the lines still reversible within each
group. The DAG in Figure 3(b) has root 3.

| Prior singleton targets | Compatible roots | Worst remaining lines for targets 1–9 |
| --- | --- | --- |
| none | 1–9 | 7, 6, 4, 7, 3, 7, 7, 7, 7 |
| 5 | 1, 2, 3, 4 | 2, 1, 1, 2, 3, 3, 3, 3, 3 |
| 5, 2 | 3, 4 | 1, 1, 0, 0, 1, 1, 1, 1, 1 |

After targeting 5, the figure's graph has exactly the lines 1 — 2,
2 — 3, and 3 — 4. Its printed middle row is 3, 2, 2, 3, 4, 4, 4, 4, 4,
one above the recomputed count for every target. In particular the printed
4 exceeds the three lines that were available to remain. The other two
rows agree with the replay. The minimum-score targets, with the paper's
tie rule, are 5, 2, then 3. The last step leaves no line.
[Figure 3, p. 931](https://people.math.ethz.ch/~peterbu/Files/Manuscripts/active-learning.pdf#page=6) ·
[Smallest-label tie rule, p. 933](https://people.math.ethz.ch/~peterbu/Files/Manuscripts/active-learning.pdf#page=8) ·
[Replay](../../replay/OptSingleFigure3.lean) ·
[Machine-readable results](../../replay/fixtures/opt-single-figure3.json)

## What remains open

For a general essential graph, the coloring and covered-arrow hypotheses
of `identifies_iff_ceilLog2_le` remain open, as do Lemma 1's localization to
chain components and the remaining parts of Theorem 2. The full correctness
and running time of Algorithms 2 and 3 also remain open. In particular,
the OptSingle calculation assumes representatives cover the outcome
scores. A general proof that the clique-prefix LexBFS step produces
such representatives and the proof of Proposition 5 are separate.
The proofs concern graphical classes. The probability-model step in
Theorem 10(i) of the 2012 paper remains open.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | Int. J. Approx. Reason. 55 (2014) | Source comparison of Figure 3(c), Algorithm 2 and coloring construction | `gpt-6.3-astra` | `persistent` | The second row reports four remaining edges where only three undirected edges remain. Color 4 needs three bits in ordinary binary. |
