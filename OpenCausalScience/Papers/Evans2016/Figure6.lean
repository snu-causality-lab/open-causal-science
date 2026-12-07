module
public import OpenCausalScience.Papers.Evans2016.LatentProjection
public import OpenCausalScience.Papers.Evans2016.DAGProjection

/-! # Figure 6 and Examples 4.5 and 4.7

Evans (2016), "Graphs for margins of Bayesian networks", Scandinavian
Journal of Statistics 43(3), 625–648, https://doi.org/10.1111/sjos.12194.
Checked against arXiv:1408.1809v2 (21 August 2015), Example 4.5, Figure 6
and Example 4.7 on pp. 12–13, https://arxiv.org/pdf/1408.1809v2#page=12,
and the illustration of Theorem 4.10 on pp. 14–15.

Vertex `k` of the paper is `k - 1`. Figure 6(a) has the arrows
`7 → 2`, `1 → 2`, `2 → 5`, `2 → 6`, `1 → 4` and `1 → 3`. Its latent
projections over `{1, 3, 4, 5, 6, 7}`, `{2, 3, 4, 5, 6, 7}` and
`{3, 4, 5, 6, 7}` are the mDAGs drawn in Figure 6(b), (c) and (d).
Theorem 4.10 then gives the two orders of projection shown in the figure.
-/

namespace OpenCausalScience.Papers.Evans2016.Figure6

open MarginalizedDAG MarginalizedDAG.MDAG LatentProjection DAGProjection

@[expose] public section

/-- Figure 6(a). -/
def figure6a : DAG 7 where
  edge u v := decide ((u.val, v.val) ∈ [(6, 1), (0, 1), (1, 4), (1, 5), (0, 3), (0, 2)])
  rank v := if v.val = 0 ∨ v.val = 6 then 0 else if v.val ≤ 3 then 1 else 2
  edge_increases := by decide

/-- `{1, 3, 4, 5, 6, 7}`: project out vertex `2`. -/
def keepB : VertexSet 7 := fun v => v.val != 1

/-- `{2, 3, 4, 5, 6, 7}`: project out vertex `1`. -/
def keepC : VertexSet 7 := fun v => v.val != 0

/-- `{3, 4, 5, 6, 7}`: project out vertices `1` and `2`. -/
def keepD : VertexSet 7 := fun v => decide (2 ≤ v.val)

/-- The directed edges drawn in Figure 6(b). -/
def arrowsB : DAG 7 where
  edge u v := decide ((u.val, v.val) ∈ [(6, 4), (6, 5), (0, 4), (0, 5), (0, 3), (0, 2)])
  rank v := if v.val = 0 ∨ v.val = 6 then 0 else 1
  edge_increases := by decide

/-- The directed edges drawn in Figure 6(c). -/
def arrowsC : DAG 7 where
  edge u v := decide ((u.val, v.val) ∈ [(6, 1), (1, 4), (1, 5)])
  rank v := if v.val = 6 then 0 else if v.val = 1 then 1 else 2
  edge_increases := by decide

/-- The directed edges drawn in Figure 6(d). -/
def arrowsD : DAG 7 where
  edge u v := decide ((u.val, v.val) ∈ [(6, 4), (6, 5)])
  rank v := if v.val = 6 then 0 else 1
  edge_increases := by decide

/-- The facet `{2, 3, 4}`. -/
def facetC : VertexSet 7 := fun v => decide (1 ≤ v.val ∧ v.val ≤ 3)

/-- The facet `{3, 4, 5, 6}`. -/
def facetD : VertexSet 7 := fun v => decide (2 ≤ v.val ∧ v.val ≤ 5)

/-- Figure 6(b): the bidirected facet `{5, 6}`. -/
abbrev figure6b : MDAG 7 := ofArrows keepB arrowsB fun _ : Fin 1 => pair 4 5

/-- Figure 6(c): the bidirected facet `{2, 3, 4}`. -/
abbrev figure6c : MDAG 7 := ofArrows keepC arrowsC fun _ : Fin 1 => facetC

/-- Figure 6(d): the bidirected facet `{3, 4, 5, 6}`. -/
abbrev figure6d : MDAG 7 := ofArrows keepD arrowsD fun _ : Fin 1 => facetD

/-- Example 4.7: projecting out `2` turns `7 → 2 → 5` and `7 → 2 → 6` into
`7 → 5` and `7 → 6` and adds the bidirected facet `{5, 6}`. -/
theorem figure6b_projection : (ofDAG figure6a).project keepB = figure6b :=
  project_ofDAG_eq_ofArrows _ _ _ _ (by decide) (by decide) (by decide)

theorem figure6c_projection : (ofDAG figure6a).project keepC = figure6c :=
  project_ofDAG_eq_ofArrows _ _ _ _ (by decide) (by decide) (by decide)

theorem figure6d_projection : (ofDAG figure6a).project keepD = figure6d :=
  project_ofDAG_eq_ofArrows _ _ _ _ (by decide) (by decide) (by decide)

/-- The drawn bidirected hyperedges are facets. -/
theorem drawn_facets :
    figure6b.IsFacet (pair 4 5) ∧ figure6c.IsFacet facetC ∧ figure6d.IsFacet facetD := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact (isFacet_bidirectedGraph_iff _ _ _).mpr (by decide)

/-- Theorem 4.10 on Figure 6: projecting out `2` and then `1`, or `1` and then
`2`, gives Figure 6(d). -/
theorem figure6_projection_order :
    figure6b.project keepD = figure6d ∧ figure6c.project keepD = figure6d := by
  have insideB : ∀ v, keepD v = true → keepB v = true := by decide
  have insideC : ∀ v, keepD v = true → keepC v = true := by decide
  constructor
  · rw [← figure6b_projection, project_project_of_subset _ insideB, figure6d_projection]
  · rw [← figure6c_projection, project_project_of_subset _ insideC, figure6d_projection]

/-- Example 4.5 in Figure 6(a): `{3, 4, 5, 6}` shares the hidden common cause `{1}`
with respect to `{1, 2}`. -/
theorem example45_dag :
    (ofDAG figure6a).HiddenCommonCause (fun v => decide (v.val ≤ 1)) facetD :=
  ⟨single 0, ⟨0, rfl, fun _ => single_eq_true⟩, by decide, by decide⟩

/-- Example 4.5 in Figure 6(c): `{3, 4, 5, 6}` shares the hidden common cause
`{2, 3, 4}` with respect to `{2}`. -/
theorem example45_mdag : figure6c.HiddenCommonCause (fun v => decide (v.val = 1)) facetD := by
  refine ⟨facetC, by decide, by decide, fun w member => ?_⟩
  have cases : w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 := by revert w; decide
  rcases cases with rfl | rfl | rfl | rfl
  · exact ⟨2, by decide, .inl rfl⟩
  · exact ⟨3, by decide, .inl rfl⟩
  · exact ⟨1, by decide, .inr ⟨by decide, .arrow (by decide)⟩⟩
  · exact ⟨1, by decide, .inr ⟨by decide, .arrow (by decide)⟩⟩

end

end OpenCausalScience.Papers.Evans2016.Figure6
