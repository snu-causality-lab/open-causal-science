# Hauser and Bühlmann (2012), interventional Markov equivalence

<!-- topic: Experimental design -->

[Paper index](../paper-checks.md)

For each perfect-intervention target, the paper removes incoming arrows
to targeted variables. A set of targets is conservative when every
vertex is outside at least one target. Theorem 10 uses these cut graphs
to characterize equivalence over known targets. [Theorem 10, p. 2414](https://www.jmlr.org/papers/volume13/hauser12a/hauser12a.pdf#page=6)

## The graphical criteria in Theorem 10

[InterventionalEquivalence.lean](../../OpenCausalScience/Papers/HauserBuhlmann2012/InterventionalEquivalence.lean)
formalizes the graphical forms of (ii)–(iv) on finite labelled DAGs.

| Declaration | Conclusion |
| --- | --- |
| `cut_dConnections_iff_cut_signatures` | Agreement of graphical d-connections for each cut DAG is equivalent to agreement of the skeleton and v-structures in each regime. |
| `cut_signatures_iff_observational_and_cut_skeletons` | For conservative targets, the per-regime signatures agree exactly when the observational signatures and all cut skeletons agree. |
| `cut_skeleton_iff_crossing_directions` | With a shared observational skeleton, a cut skeleton records the directions of the arrows with exactly one endpoint in its target. This includes the assertion in Lemma 47. |
| `cutSignaturesMatch_iff` | The Boolean comparison is true exactly when every graphical d-connection query has the same answer in each regime. |

The proof reuses [Verma and Pearl's characterization](verma-pearl-1990-dag-equivalence.md).
A covered reversal between equally targeted endpoints disappears when
both endpoints are targeted and remains a covered reversal when neither
is targeted. This gives the direction from the observational signature
and the cut skeletons to per-regime equivalence. The probability
model equality in Theorem 10(i) and the characterization of
interventional essential graphs in Theorem 18 remain open here.
[Theorem 10 and Lemma 47 proofs](https://www.jmlr.org/papers/volume13/hauser12a/hauser12a.pdf#page=41)

## Figure 2

[Figure2.lean](../../OpenCausalScience/Papers/HauserBuhlmann2012/Figure2.lean)
checks all three seven-vertex DAGs. The observational signatures agree
pairwise. Under the observational regime and the intervention on
vertex 4, the signatures of `D` and `D₁` still agree. After cutting
arrows into vertex 4, the adjacency between 3 and 4 is absent in `D`
and present in `D₂`, which distinguishes their cut signatures.
[Figure 2, p. 2415](https://www.jmlr.org/papers/volume13/hauser12a/hauser12a.pdf#page=7)

## A chain with a left-endpoint source

[SourceChain.lean](../../OpenCausalScience/Papers/HauserBuhlmann2012/SourceChain.lean)
checks the one-sided chain in §3.4. In a path with no unshielded
collider, a forward first edge forces every later edge to point forward.
An intervention at the left endpoint fixes that first edge from the
cut skeleton. The general correctness of Algorithm 1 still requires
the strong-protection invariant and the proof that every undirected
edge can vary among equivalent DAGs.
[Section 3.4 and Algorithm 1](https://www.jmlr.org/papers/volume13/hauser12a/hauser12a.pdf#page=11)

## Exact reference construction of the essential graph

[EssentialGraph.lean](../../OpenCausalScience/Papers/HauserBuhlmann2012/EssentialGraph.lean)
orients the observational skeleton by each topological order and
compares the signatures after intervention. For finite labelled DAGs
and conservative targets, `complete_orders` shows that every member of
the intervention equivalence class occurs in the search.
`invariant_arrow_iff` proves the reference arrow test for every adjacent
pair. `line_has_both_orientations` gives two representatives with
opposite arrows for an undirected edge. Algorithm 1's replacement
invariant and termination at this reference graph remain open.
The [Hauser and Bühlmann (2014) record](hauser-buhlmann-2014-active-learning.md)
uses these equivalence classes to check the target count in Corollary 2
of the follow-up paper.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | JMLR 13 (2012) | Source comparison of Theorems 10 and 18, Figure 2 | `gpt-6.3-astra` | `persistent` | The equivalence theorem requires conservative targets. Comparing cut skeletons does not by itself prove distributional equivalence in Lean. |
