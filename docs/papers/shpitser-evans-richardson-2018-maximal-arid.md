# Shpitser, Evans and Richardson (2018), maximal arid projection

<!-- topic: Graphical Markov models -->

[Paper index](../paper-checks.md)

The paper uses reachable closures of sets of random vertices in a
conditional ADMG (CADMG). The closure $\langle S \rangle_G$ is the smallest
reachable superset of $S$. A graph is arid when
$\langle v \rangle_G = \{v\}$ for every vertex. Definition 13 builds the
maximal arid projection $G^\dagger$. The paper shows that $G^\dagger$ is a
maximal arid graph and that fixing commutes with the projection.
[UAI 2018, §4.1–4.3, pp. 4–6](https://www.auai.org/uai2018/proceedings/papers/255.pdf#page=4)
The proceedings PDF gives short proofs of Propositions 9–11, 15 and 16.
It refers to a separate appendix for the other proofs. The Lean results
below are derived from the graph definitions.

## Reachable closures

[ReachableClosure.lean](../../OpenCausalScience/Papers/RichardsonEtAl2023/ReachableClosure.lean)
uses the fixing orders and fixability test of
[Shpitser (2023)](shpitser-2023-id-failure.md), the reachable sets of
[Tian (2004)](tian-2004-conditional-effects.md) and the fixing operation of
[Richardson et al. (2023)](richardson-et-al-2023-nested-markov.md). Sets
are lists, and set equalities are stated as membership equivalences.
`reachableClosure graph current target` fixes, while possible, a
fixable vertex outside the target.

- `reachableClosure_spec`: the result is a reachable closure. It is
  reachable, it contains the target, and every vertex fixable in it lies
  in the target.
- `closure_unique` proves Proposition 3, `setReachable_inter`
  Proposition 2, `mem_reachableClosure_within` Proposition 4 and
  `exists_child_in_closure` Lemma 5. None of them needs acyclicity.
- In an acyclic graph, `reaches_target_in_closure` gives each vertex of
  a closure a directed path inside it to the target.
  `districtConnected_of_fixables` shows that a closure whose target lies
  in one of its districts is bidirected-connected.
- `Arid` follows Definition 7 and is decidable.
  `arid_iff_singletons_reachable` restates it as
  reachability of every singleton, and `arid_congr_graph` shows that it
  depends only on the directed and bidirected edges.

Theorem 6 quotes Theorem 2 of
[Drton, Foygel and Sullivant](drton-foygel-sullivant-2011-global-identifiability.md).
Its graphical content is `obstruction_iff_not_arid`. For acyclic graphs,
Lean proves that a nontrivial converging arborescence with a connected
bidirected part exists exactly when the graph is not arid.

## The projection and Theorem 19

[MaximalAridProjection.lean](../../OpenCausalScience/Papers/ShpitserEtAl2018/MaximalAridProjection.lean)
defines `maximalAridProjection graph current` on the conditional graph
with random list `current`. It has $a \to b$ when $a \neq b$, $b$ is random
and $a \in \mathrm{pa}_G(\langle b \rangle_G)$. The parent $a$ may be fixed. It has
$a \leftrightarrow b$ between distinct random vertices when neither directed
condition holds and $\langle \{a, b\} \rangle_G$ is bidirected-connected.
No other edges are present. Acyclicity is a rank hypothesis where it is
listed below.

| Source statement | Lean declarations | Graph assumptions |
| --- | --- | --- |
| Proposition 9 | `exists_sibling_in_closure` | acyclic |
| Proposition 10 | `arid_of_ancestral` | acyclic ADMG |
| Proposition 11 | `two_fixable_of_arid` | acyclic ADMG |
| Proposition 14 | `projection_keeps_arrow`, `projection_keeps_sibling` | $b$ random; (ii) acyclic, $a$ random |
| Proposition 15 | `descendant_projection_iff` | acyclic; paths among random vertices |
| Proposition 16 | `projection_ranked`, `projection_simple`, `projection_head_random` | acyclic for the first two |
| Proposition 17 | `district_of_projection`, `district_of_projection_within` | $S$ reachable for the second statement |
| Theorem 19, reachability | `fixingSequence_in_projection`, `fixingOrder_in_projection`, `setReachable_in_projection` | acyclic |
| Theorem 19, commutation | `projection_after_fixing` | $S$ reachable |
| Corollary 20 | `reachableClosure_projection_subset` | acyclic |
| Proposition 21 | `projection_arid`, `projection_maximal` | acyclic ADMG |
| Lemma 22 | `pair_closure_eq_of_parent` | Random vertices, the `parentOfClosure` condition, and a bidirected-connected pair closure |

For an ADMG, `descendant_projection_iff` is Proposition 15, since every
vertex is random. `district_of_projection_within` proves the second part
of Proposition 17. For $S$ reachable in $G$, each district of
$\varphi_{V \setminus S}(G^\dagger)$ lies in a district of
$\varphi_{V \setminus S}(G)$. Reachability in $G^\dagger$ is not assumed.

Theorem 19 is proved without Lemma 18. In a reachable set $S$, a
projected arrow $a \to b$ comes from a directed path inside
$\langle b \rangle_G \subseteq S$. Hence descendants and districts in
$G^\dagger$ within $S$ are descendants and districts in $G$. Each vertex
fixable in $G$ after a fixing sequence is therefore fixable in $G^\dagger$
after the same sequence. `projection_after_fixing` states
$(\varphi_{V \setminus S}(G))^\dagger = \varphi_{V \setminus S}(G^\dagger)$
as an equality of `MixedGraph`s. Here $\varphi_{V \setminus S}$ removes the
arrowheads at vertices outside $S$, as in `fixings_remove_arrowheads_at_fixed_set`.
The equality holds for any conditional graph, without acyclicity. It
uses Proposition 4 and the fact that fixability inside $S$ ignores the
removed arrowheads.

Proposition 21 is proved for an acyclic ADMG. `Maximal` follows
Definition 12 through `DenselyConnected`. For aridity, suppose some
$\langle v \rangle_{G^\dagger}$ has a second vertex. Proposition 9 gives a
$G^\dagger$-sibling $b$ of $v$ in it. Corollary 20 puts $b$ in
$\langle v \rangle_G$. Lemma 5 then puts $b$ in
$\mathrm{pa}_G(\langle v \rangle_G)$, which excludes $v \leftrightarrow b$
from $G^\dagger$. For maximality, Corollary 20 and Proposition 17 carry
bidirected-connectedness from $\langle \{a, b\} \rangle_{G^\dagger}$ to
$\langle \{a, b\} \rangle_G$.

## Figures 2 and 4

[Figures.lean](../../OpenCausalScience/Papers/ShpitserEtAl2018/Figures.lean)
evaluates Definition 13 in the kernel and compares the result edge by
edge with the published panels.

- Figure 2 (p. 5): the projections of (a) and (c) are (b) and (d).
  In (a), $\langle c \rangle = \{b, c\}$. In (c),
  $\langle a \rangle = \{a, b\}$ and $\langle c \rangle = \{b, c\}$.
- Figure 4 (p. 9): the projection of (a) is (b). In (a),
  $\langle bp \rangle = \{x, bp\}$ and
  $\langle \{bp, y\} \rangle = \{x, bp, y\}$.
  [§7 and Figure 4, p. 9](https://www.auai.org/uai2018/proceedings/papers/255.pdf#page=9)
- Through Proposition 21, panels (b) and (d) of Figure 2 and panel (b)
  of Figure 4 are arid and maximal. As §7 notes, Figure 4(b) is not
  ancestral, since $bp \leftrightarrow y$ and $bp \to \Delta bmi \to y$.

## What remains open

Lean proves no probabilistic statement from the paper. Lemma 18 is not
formalized, and the proof of Theorem 19 above does not use it. The
invariance results of §4.4 are not formalized: the collider-path
Lemmas 23–24, the Markov blanket equality of Theorem 25, the
correspondence of intrinsic sets in Proposition 26 and
$\mathcal{P}_n(G) = \mathcal{P}_n(G^\dagger)$ in Theorem 30. The SEM results of
§§5–6, including Theorems 34 and 35 and the identifiability statement
of Theorem 6, are also not formalized.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | UAI 2018, proceedings PDF | Source comparison of Propositions 2–4, Definition 7 and Theorem 19 | `gpt-6.3-astra` | `persistent` | Closure uses intersections of reachable sets. Preservation under maximal arid projection is separate from the linear SEM conclusion. |
