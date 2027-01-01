# Tikka and Karvanen (2018), identification by pruning

<!-- topic: Identification -->

[Paper index](../paper-checks.md)

This record follows *Enhancing Identification of Causal Effects by Pruning*, JMLR 18(194), 2018. The PDF SHA-256 is `19ca96ff287da6bcd605c345704b8055212ac9ffe7decb3c9f857a73fb639802`. [JMLR paper](https://www.jmlr.org/papers/v18/17-563.html)

## Candidate vertices and latent projection

Corollary 11 selects \(Z=\operatorname{An}(Y)_G\setminus\operatorname{Co}(Y)_{G_{\bar X}}\). Ancestry includes \(Y\) itself. The connectivity set starts from any member of \(Y\) and ignores edge directions after cutting incoming edges at \(X\). The corollary permits pruning when the induced graph on \(V\setminus Z\) equals the latent projection onto the same vertices. [Corollary 11](https://www.jmlr.org/papers/volume18/17-563/17-563.pdf#page=10)

[GraphPruning.lean](../../OpenCausalScience/Papers/TikkaKarvanen2018/GraphPruning.lean) computes the candidate set with the finite graph worklist. `mem_candidates_iff` proves its membership criterion. `candidate_boundary_edge_is_cut` shows that an original marked edge from the post-intervention connectivity set to a candidate has an arrowhead at an intervention vertex. For distinct retained endpoints, `projected_edge_iff` relates the finite search to paths with the specified endpoint marks, distinct latent interior vertices, and no interior collider. Its tail–head and head–head cases specialize to the directed and bidirected edges of a semi-Markovian projection. `induced_edge_survives_projection` proves that the projection retains every induced edge. [Definition 2](https://www.jmlr.org/papers/volume18/17-563/17-563.pdf#page=5)

## Published examples

[Figures2And4.lean](../../OpenCausalScience/Papers/TikkaKarvanen2018/Figures2And4.lean) computes the candidate set and then compares every pair of endpoint marks on the retained vertices.

- `Figure2.removes_w₁_and_w₂` computes the candidate set \(\{W_1,W_2\}\). `Figure2.projection_equals_induced` checks equality on the retained vertices \(X,Z,Y\). [Figure 2](https://www.jmlr.org/papers/volume18/17-563/17-563.pdf#page=10)
- `Figure4.w_is_candidate` computes the candidate set \(\{W\}\). `Figure4.projection_differs_exactly_at_treatment_confounding` checks that the projection adds exactly \(X_1\leftrightarrow X_2\), via \(X_1\leftrightarrow W\to X_2\). The candidate set therefore fails the graph equality test. [Figure 4](https://www.jmlr.org/papers/volume18/17-563/17-563.pdf#page=12)

## Open causal argument

Theorem 9 assumes that \(X\) intercepts every path from \(Z\) to \(Y\), that \(X\cap Z=\varnothing\), and that the induced and projected graphs agree. It states \(P_x(y)=P'_x(y)\), where the right-hand effect is obtained in the reduced graph from the observational marginal \(P'=P(V\setminus Z)\). Corollary 10 permits dropping certain interventions under additional path and descendant conditions. The next section gives the unit-level causal equality for directed mechanism substitution. [Theorem 9 and Corollary 10](https://www.jmlr.org/papers/volume18/17-563/17-563.pdf#page=9)

## Substitution of removed directed mechanisms

[LatentSubstitution.lean](../../OpenCausalScience/Papers/TikkaKarvanen2018/LatentSubstitution.lean)
constructs the retained mechanisms by recursively substituting each
removed parent. If every directed path through removed vertices
between retained endpoints has a corresponding induced edge,
`substituted_response` proves equality on each unit under any
intervention on retained vertices. `substituted_mass` gives equality
for observational and interventional events that read only retained
vertices. This retains the original unit law with arbitrary shared
noise. The semi-Markovian latent-source conditions of Theorem 9
and intervention reduction in Corollary 10 remain open.

## Review history

| Reviewed | Checked edition | Scope | Model ID | Effort | Evidence |
| --- | --- | --- | --- | --- | --- |
| 2027-01-01 | JMLR 18(194), 2018 | Source comparison of Definition 2, Corollary 11 and its projection premise | `gpt-6.3-astra` | `persistent` | Connectivity is computed after cutting treatment inputs. Removing the selected vertices also requires equality of the induced graph and the projection. |
