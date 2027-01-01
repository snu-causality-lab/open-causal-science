# Correa and Bareinboim (2019), statistical transportability

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

> **Verified counterexample** · [Lemma 4](#lemma-4-on-a-chain) · On the chain `K → Z → X` with `C = W = {X}`, the lemma's condition holds for `H = {Z}` and for `H = ∅`, but in both cases `Q[X ‖ H]` differs from `∑_{w∖c} P(w) = P(x)` at some parent value.

The checks use *From Statistical Transportability to Estimating the Effect
of Stochastic Interventions*, IJCAI-19, pp. 1661–1667, Sections 3–4. The
task is to compute `P*(y | x)` from the source joint `P(v)` and a target
margin `P*(w)`, using the source and target diagrams `G` and `G*`. Section
5 on dynamic plans is not checked here.
[Proceedings](https://www.ijcai.org/proceedings/2019/230) ·
[PDF](https://www.ijcai.org/proceedings/2019/0230.pdf)

## C\*-factors and Lemma 3

[CStarFactor.lean](../../OpenCausalScience/Papers/CorreaBareinboim2019/CStarFactor.lean)
represents a model in the form of Equation (2). It has a finite list of
exogenous atoms with rational weights and, for each binary vertex, a
kernel `P(vᵢ | paᵢ, uᵢ)` evaluated at a full assignment and an atom.
`Model.factor` is the c\*-factor `Q[C ‖ H]` of Equation (3). It sums over the
values of `H` and over all atoms. When the kernels of `C ∪ H` read only
`u(C ∪ H)`, this sum agrees with the source's sum over those variables.
`Model.factor_all_eq_joint` checks `Q[V ‖ ∅] = P(v)`.
[IJCAI-19, Equations (2)–(3)](https://www.ijcai.org/proceedings/2019/0230.pdf#page=3)

Lemma 3 states `Q*[C ‖ H] = Q[C ‖ H]` when no selection node points into
`C ∪ H`. The source places `Tᵢ → Vᵢ` whenever `fᵢ ≠ fᵢ*` or
`P(Uᵢ) ≠ P*(Uᵢ)` is possible. `c_star_invariance` takes the absence of such
changes as explicit hypotheses. In both domains the kernels of `C ∪ H` are
one common function `shared` of the assignment and of a key that extracts
the exogenous part they read. The key also has the same distribution in
both domains on a duplicate-free list that covers both atom lists. The
lemma's conclusion then holds at every assignment. The proof groups the
sum over atoms by key value (`weighted_sum_by_key`). When the exogenous
components are independent, equal distributions of each `Uᵢ` give equal
distributions of the key. The step from the drawing of `G*` to these
hypotheses is not formalized.
[IJCAI-19, Lemma 3](https://www.ijcai.org/proceedings/2019/0230.pdf#page=5)

## Lines 6–8 of Transport\*

[TransportStar.lean](../../OpenCausalScience/Papers/CorreaBareinboim2019/TransportStar.lean)
gives the composition step of Algorithm 2 and Equations (19) and (23).
`transport_star_cell` has the following premises:

- Lemma 2 in the target, `P*(y | x) = Q*[A ‖ H] / ∑_y Q*[A ‖ H]`;
- the decomposition of line 7, a sum over the values of `W ∩ H` of the
  factor of `N` times the factors of the components in `I`;
- Lemma 4 for the factor of `N`, Equation (22);
- the source expressions that Identify\* returns for the components in `I`,
  at the cells used;
- the kernel and exogenous-distribution hypotheses of `c_star_invariance`
  for the components in `I`.

From these it derives the formula returned at line 8. All target factors
in `I` are replaced by source expressions through Lemma 3.
`normalized_mixture` performs the division of line 8 when the factors in
`I` sum to one over the outcome:
`[∑_b p(b) q(y, b)] / [∑_y ∑_b p(b) q(y, b)] = ∑_b (p(b) / ∑_b p(b)) q(y, b)`.
This is the step from Equation (20) to Equation (25).
Lemma 1 (c\*-decomposition), Lemma 2 and Theorem 1 (Identify\*) are not
formalized, and neither is the completeness result of Theorem 2.
The output line of Algorithm 2 prints `P*(y | w)`. Lines 1 and 8 compute
`P*(y | x)`.
[IJCAI-19, Algorithm 2](https://www.ijcai.org/proceedings/2019/0230.pdf#page=5)

## Example 1

[Example1.lean](../../OpenCausalScience/Papers/CorreaBareinboim2019/Example1.lean)
proves general theorems for the Markovian models of Figure 1(a–b). Each
model is given by tables `P(w)`, `P(x | w)` and `P(y | x, w)` over arbitrary
finite value lists. No selection node points to `Y`, so both domains share
the table of `Y`. The value lists need not be duplicate-free, and the
normalization premises are stated over the same lists.

- `transport_invariant_outcome` proves
  `P*(y | x) = ∑_w P(y | x, w) P*(w, x) / ∑_w P*(w, x)`. Here
  `P(y | x, w)` is computed from the source joint and `P*(w, x)` from the
  target joint.
- `equation_18` proves Equation (18) for case C2, where the selection node
  points to `X`. `P*(x | w)` comes from the target margin on `(W, X)` and
  `P(w)` from the source joint.
- `equation_1` proves Equation (1) for case C1, where the selection node
  points to `W`. `P(x | w)` comes from the source joint and `P*(w)` from
  the target margin.

The source prints the formulas without a positivity condition. The theorems
add a support premise. In case C2, `P(x | w)` must be nonzero for every `w`
with nonzero target mass at `(w, x)`. In case C1, `P(w)` must be nonzero for
every such `w`. Given the shared tables, both premises say that
`P(w, x) ≠ 0` wherever `P*(w, x) ≠ 0`. With Lean's `q / 0 = 0`, the other
cells contribute zero to both sides.
[IJCAI-19, Example 1](https://www.ijcai.org/proceedings/2019/0230.pdf#page=1) · [Equation (1)](https://www.ijcai.org/proceedings/2019/0230.pdf#page=2) ·
[Equations (17)–(18)](https://www.ijcai.org/proceedings/2019/0230.pdf#page=4)

## Example 3

[Example3.lean](../../OpenCausalScience/Papers/CorreaBareinboim2019/Example3.lean)
transports `P*(y | x, z)` on Figure 3. Selection nodes in `G*` point to `Z`
and `A`, and only `P*(x, a)` is observed in the target.
[IJCAI-19, Example 3 and Figure 3](https://www.ijcai.org/proceedings/2019/0230.pdf#page=5)

`transport_star_trace` replays Lemma 2 and lines 1–5 on `G*` without its
selection nodes. The ancestors of `{Y, X, Z}` are `{C, Z, D, X, A, Y}`. With
the edges out of `{X, Z}` deleted, the component of `Y` is `{D, X, A, Y}`.
Relative to `{X, Z}` this is the c\*-component `(X ‖ A, Y, D)`, which gives
`A = {Y, X}` and `H = {A, D}`. Relative to `{Y, X, A}`, the graph
`G*[A ∪ H]` has the c\*-components `(Y ‖ D)` and `(X, A ‖ ∅)`. Only the
second meets the vertices pointed to by selection nodes, and its variables
are observed in the target. The source captions Figure 3(c) as
`G*[An(Y, X, Z)]`. The drawing shows `G*[A ∪ H]` on `{X, A, D, Y}`, as the text
states.

The exact models follow `G` and `G*`. They have independent latents for
`Z ↔ Y`, `F ↔ D` and `X ↔ A` with the same distribution in both domains.
All kernels agree except those of `Z` and `A`. In the source, `Z` reads `C` and the
latent shared with `Y`. In the target, `Z` reads only `C`, and `A` also
reads `X`. `joints_positive` checks that every observed cell has positive
probability in both domains. The theorems check the following at every
cell:

- `target_lemma_two`: Equation (20), Lemma 2 in the target;
- `target_decomposition`: the sum over `a` in line 7;
- `target_lemma_four`: Equation (22), `Q*[X, A ‖ ∅] = P*(x, a)`;
- `equation_24`: the source expression for `Q[Y ‖ D]` returned by
  Identify\*, computed from `P(v)`.

`factor_y_invariant` derives `Q*[Y ‖ D] = Q[Y ‖ D]` from `c_star_invariance`.
`transport_star_line_eight` instantiates `transport_star_cell`.
`equation_25` then derives Equation (25),
`P*(y | x, z) = ∑_a P*(a | x) ∑_d P(d | z) ∑_{z'} P(y | x, z', d, a) P(z')`,
with `normalized_mixture`. The identifiability of `Q[Y ‖ D]` from `P(v)` is
checked in this model. A proof for all models compatible with `G` would
need Identify\*.
[IJCAI-19, Equation (25)](https://www.ijcai.org/proceedings/2019/0230.pdf#page=6)

## Lemma 4 on a chain

Lemma 4 takes disjoint sets `C` and `H`. Its premise is `H ⊆ An(C)` in
the graph with outgoing edges at `W` deleted. It states that `C ⊆ W` implies
`Q[C ‖ H] = ∑_{w∖c} P(w)`.
[IJCAI-19, Lemma 4 and Equation (21)](https://www.ijcai.org/proceedings/2019/0230.pdf#page=5)

[Lemma4.lean](../../OpenCausalScience/Papers/CorreaBareinboim2019/Lemma4.lean)
uses the chain `K → Z → X` with `C = W = {X}`. `lemma_four_condition`
checks that no edge leaves `X` and that `K` and `Z` are ancestors of `X`,
so the condition holds for `H = {Z}` and for `H = ∅`. The right side of
Equation (21) is `P(x)`, and `P(X = 1) = 1/2` in the Markovian model of
`lemma_four_fails`. The argument of `Q[X ‖ Z]` is `k`, and `Q[X = 1 ‖ Z]`
is `5/8` at `k = 1` and `3/8` at `k = 0`. The argument of `Q[X ‖ ∅]` is
`z`, and `Q[X = 1 ‖ ∅]` is `3/4` at `z = 1` and `1/4` at `z = 0`. The text
applies the lemma when `N_A ∪ N_H ⊆ An(W)` in `G*` and `N_A ⊆ W`, and the
chain meets those conditions too. Example 3 uses the lemma for
`(X, A ‖ ∅)`, where `{X, A}` contains its own parents.
`target_lemma_four` checks Equation (22) there. Whether Transport\* can
produce a component like this chain at line 6 is not checked here.

## Related records

The [Tian–Pearl record](tian-pearl-2003-q-decomposition.md) checks
ancestral marginalization and the c-component product used by Identify.
The [Park–Lee record](park-lee-2026-scb-transportability.md) uses
source–target factor equalities for partial transportability bounds. The
[gID erratum](lee-correa-bareinboim-2019-gid.md) concerns identification
from several experimental distributions.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | IJCAI 2019 | Source comparison of Lemma 4 and Transport* lines 6–8 | `gpt-6.3-astra` | `persistent` | The two choices of H meet the displayed chain example’s set conditions. The objection is to the claimed factor identity. |
