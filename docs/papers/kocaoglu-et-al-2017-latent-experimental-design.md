# Kocaoglu, Shanmugam and Bareinboim (2017), experimental design with latent variables

<!-- topic: Experimental design -->

The paper models unmeasured confounders as exogenous latent roots and
learns ancestral relations among observed variables by intervening on
sets of those variables. Its independence oracle is assumed faithful to
the post-intervention distributions. [Assumptions and Lemma 1](https://papers.nips.cc/paper_files/paper/2017/file/291d43c696d8c3704cdbe0a72ade5f6c-Paper.pdf#page=4)

[AncestralRelations.lean](../../OpenCausalScience/Papers/KocaogluEtAl2017Latent/AncestralRelations.lean)
proves the graphical part of Lemma 1. After removing incoming arrows
at the intervention targets, an unconditioned active walk from a
randomized observed vertex must follow arrows downstream. Since latent
vertices are roots, the walk stays within the observed induced graph.
`randomized_dconnected_iff_observable_ancestry` gives the equivalence
between this d-connection test and post-intervention directed ancestry.
The graph theorem uses the root condition. The paper uses faithfulness
to replace the graphical test with statistical dependence.

`strongly_separating_design_recovers_ancestry` proves the graphical
closure step of Algorithm 1. Each positive test is an ancestral
relation in the original observed graph. For each original observed
arrow, a strongly separating design includes an experiment that targets
its tail and leaves its head outside the target, so the arrow survives
in at least one experiment. The final transitive closure therefore
recovers exactly the original observed ancestry. This assumes a
strongly separating design is supplied. The construction and its
intervention bound, and subsequent direct-edge and latent-confounder
recovery, remain open in Lean. [Lemma 2 and Theorem 1](https://papers.nips.cc/paper_files/paper/2017/file/291d43c696d8c3704cdbe0a72ade5f6c-Paper.pdf#page=4) · [Algorithm 1](https://papers.nips.cc/paper_files/paper/2017/file/291d43c696d8c3704cdbe0a72ade5f6c-Paper.pdf#page=5)

## Adjacent latent-test targets

[AdjacentTests.lean](../../OpenCausalScience/Papers/KocaogluEtAl2017Latent/AdjacentTests.lean)
checks the target incidence for one supplied induced matching in
Algorithm 5. The input graph is the directed subgraph on observed
vertices. The matching arrows are exactly the arrows induced by their
pairwise-disjoint endpoints. The see targets are parents of those
endpoints that lie outside the matching. The do targets add the tails
of the matching arrows. [Algorithm 5](https://proceedings.neurips.cc/paper/2017/file/291d43c696d8c3704cdbe0a72ade5f6c-Paper.pdf#page=9)

`see_targets_iff` and `do_targets_iff` characterize these two sets.
`parent_is_matched_or_targeted` accounts for every incoming arrow at a
matching endpoint. `matching_arrow_cut_profile` proves that each
matching tail is targeted only in the do experiment, while each head
is left untargeted in both, so the matching arrow survives both cuts.
The cut uses the earlier `AncestralRelations.cut` definition.

`adjacent_test_fixture` checks two batches of the graph
$a\to b$, $c\to d$, $p\to a$, $q\to d$. The first batch
($a\to b$, $c\to d$) has see targets $\{p,q\}$ and do targets
$\{a,c,p,q\}$. The other batch ($p\to a$, $q\to d$) has see
targets $\{c\}$ and do targets $\{c,p,q\}$. In a four-vertex path,
`path_end_arrows_are_not_induced` checks that the first and third
arrows cannot share a batch because the middle arrow joins their
endpoints. The Lean results take each matching as input. CGA forms
them by greedy strong edge coloring. The coloring procedure and the
distribution comparisons that identify latent confounding in
Theorem 6 remain outside these results.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | NeurIPS 2017 | Source comparison of Lemmas 1–2 and Algorithm 1 | `gpt-6.3-astra` | `persistent` | The pair test uses the stated intervention targets and a faithful oracle with latent roots. It is a subroutine of the larger design. |
