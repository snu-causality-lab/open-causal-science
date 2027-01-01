# Schubert, Claassen and Magliacane (2026), local optimal adjustment

<!-- topic: Adjustment -->

[Paper index](../paper-checks.md)

> **Verified counterexample** · [Lemma 4.4, CPDAG conclusion](#the-literal-projection-can-retain-a-reversible-arrow) · The authors' identifiable example has a reversible treatment–outcome shortcut after projection.

The checked publication is *Local Causal Discovery for Statistically
Efficient Causal Inference*, AISTATS 2026, PMLR 300. The proceedings
PDF has SHA-256 `51c68bb779eb7304f66c5461ecec7e29fe0ac57994e80edaf430a6334ae23654`.
The paper assumes causal sufficiency, a faithful DAG model and an exact
conditional-independence oracle. [Proceedings](https://proceedings.mlr.press/v300/schubert26a.html)

## The literal projection can retain a reversible arrow

Use the identifiable oracle example from the authors' README. The arrows
are $0\to1\to2$, $3\to0$, $4\to0$, $3\to2$, and $4\to1$. The input
CPDAG is fully directed. The unshielded colliders at 0 and 2 fix four
arrows. Reversing $0\to1$ would create a new unshielded collider at 0.
With $0\to1$ fixed, reversing $4\to1$ would create the cycle
$0\to1\to4\to0$. The pair
with treatment 0 and outcome 2 is amenable. The modified cut removes
the treatment's strict possible descendants other than the outcome.
Here these descendants are $\{1,2\}$, so the cut removes only 1.
[Author example](https://github.com/Matyasch/load/blob/7febfc68d477b82b07e52aa50e454339f6e0ebcd/README.md#examples)

Applying Appendix D.6, Definition D.1 with cut `{1}` gives the
retained vertices `{0,2,3,4}`. It keeps `3 → 0`, `4 → 0`, and
`3 → 2`, and adds shortcuts `0 → 2` and `4 → 2`. Vertex 1 has just
one child, so its elimination adds only the directed shortcuts. The projected
DAG gives 0 and 2 the same two parents 3 and 4, in addition to the
shortcut $0\to2$. Reversing only that shortcut leaves the skeleton
and unshielded colliders equal, so $0$–$2$ is undirected in the full
CPDAG. Therefore the literal projection in Lemma 4.4 need not be a
CPDAG.
[Definition 2.2](https://raw.githubusercontent.com/mlresearch/v300/main/assets/schubert26a/schubert26a.pdf#page=3) ·
[Lemma 4.4 and Appendix D.6](https://raw.githubusercontent.com/mlresearch/v300/main/assets/schubert26a/schubert26a.pdf#page=28)

[ProjectionExample.lean](../../OpenCausalScience/Papers/SchubertEtAl2026LOAD/ProjectionExample.lean)
checks the compelled input arrows, the cut and the literal directed
edges, then proves the two projected DAGs Markov equivalent and the
shortcut reversible. It also checks that the original marked projection
has outcome parents $\{3,4\}$ after excluding the treatment. The
author's learner reruns local structure discovery after pruning the
variables. Its example likewise reports $\{3,4\}$, so this
counterexample concerns the graph-class assertion. Witte et al.'s
result for the original forbidden projection gives the maxPDAG for
the set of projected DAGs from the original class.
[Author code](https://github.com/Matyasch/load/blob/7febfc68d477b82b07e52aa50e454339f6e0ebcd/src/load/load_alg.py#L219-L229) ·
[Witte et al., Proposition 22](https://jmlr.org/papers/volume21/20-175/20-175.pdf#page=35)

## Outcome parents under the larger cut

[ProjectionParents.lean](../../OpenCausalScience/Papers/SchubertEtAl2026LOAD/ProjectionParents.lean)
proves the O-set equality for finite DAGs with a distinct descendant
outcome using the larger cut in Lemma 4.4. The generalization
`enlarged_cut_projected_parent_iff_o_set` allows a larger mask if every
added vertex is a directed nonancestor of the outcome. The proof
compares the directed projection with the forbidden projection in
Witte et al., Proposition 10. When the premise on added vertices holds,
every directed shortcut into the outcome uses only vertices already on
a causal path. The theorem concerns outcome parent sets and does not
assert that the shortcut orientations are compelled in the projected
class.
[Witte et al. companion](witte-et-al-2020-efficient-adjustment.md)

## The local amenability query

[LocalAmenability.lean](../../OpenCausalScience/Papers/SchubertEtAl2026LOAD/LocalAmenability.lean)
checks the directed-path obstruction behind one implication of Lemma 4.3.
A directed path from a treatment sibling to the outcome that avoids the
treatment remains open when conditioning on the treatment and any subset
of the sibling's parents. A positive independence answer therefore rules
out such a witness in every compatible DAG where the specified parents
remain parents. The proof of the full CPDAG equivalence requires
additional results on lifting possibly directed paths to compatible DAGs
and showing separation in the amenable case.
[Algorithm 2 and Lemma 4.3](https://raw.githubusercontent.com/mlresearch/v300/main/assets/schubert26a/schubert26a.pdf#page=5)

CGA starts from a supplied CPDAG and distinct scalar treatment and
outcome. The sibling test in `load_amenable` uses an exact CI oracle or
queries a consistent DAG extension. The projection uses the CPDAG's
marks to check for a possible descendant outcome and an amenable pair.
`load_modified_forbidden_projection` returns the literal marks as a
`PDAG`. The author-example regression checks that `0 → 2` is
reversible in the full observational class of the projected DAG
and `load_optimal_adjustment_set` returns `{3,4}`. Dropping `4 → 0` from the input gives the authors'
nonamenable control. The full local structure-learning procedure
in Algorithm 3 remains outside these checks.

From the OCS checkout, build the projection and amenability results.

```sh
lake build +OpenCausalScience.Papers.SchubertEtAl2026LOAD.ProjectionExample \
  +OpenCausalScience.Papers.SchubertEtAl2026LOAD.ProjectionParents \
  +OpenCausalScience.Papers.SchubertEtAl2026LOAD.LocalAmenability
```

From the CGA checkout, run the two author examples.

```sh
python -m pytest tests/python/test_load.py -k author_readme
```

## Review history

| Reviewed (YYYY-MM-DD) | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2026-12-31 | AISTATS 2026 proceedings PDF identified above | Lemmas 4.3 and 4.4, literal projection on the authors' identifiable example | not recorded | not recorded | Directed-path results and reversible-shortcut proof in the modules above |
| 2027-01-01 | AISTATS 2026, PMLR 300 and LOAD 7febfc6 | Source comparison of Lemma 4.4, Definition D.1 and the README example | `gpt-6.3-astra` | `persistent` | The published projection and the implementation use distinct cuts. The six arrows in the first example match the pinned README. |
