module
public import OpenCausalScience.Papers.Evans2016.LatentProjection
public import OpenCausalScience.Papers.Evans2016.DAGProjection
public import OpenCausalScience.Graph.DirectedMixedGraph

/-! # Example 6.6 and Figure 12: one three-way facet or three pairwise facets

Evans (2016), "Graphs for margins of Bayesian networks", Scandinavian
Journal of Statistics 43(3), 625–648, https://doi.org/10.1111/sjos.12194.
Checked against arXiv:1408.1809v2 (21 August 2015), Example 6.6 and
Figure 12, pp. 21–22: https://arxiv.org/pdf/1408.1809v2#page=21

The paper's observed vertices `1, 2, 3` are `0, 1, 2`. In `oneLatent` the
latent vertex `3` has all three observed vertices as children. In
`threeLatents` the latent vertices `3, 4, 5` have the children `{1, 2}`,
`{2, 3}` and `{1, 3}`. Both DAGs are canonical DAGs (Definition 4.8), so
Proposition 4.9(b) (`project_canonical`) identifies their latent
projections with Figure 12(a) and Figure 12(b). The two mDAGs have the same
ADMG, the bidirected triangle, but different facets. A direct evaluation of
the faces of both projections confirms the comparison independently of
Proposition 4.9(b).

The statistical part of Example 6.6, that the model of Figure 12(a) is
saturated while that of Figure 12(b) is not, and the measure-theoretic
Theorem 4.13 are not formalized here.
-/

namespace OpenCausalScience.Papers.Evans2016.Figure12

open MarginalizedDAG MarginalizedDAG.MDAG LatentProjection DAGProjection

@[expose] public section

/-- The three observed vertices. -/
abbrev allThree : VertexSet 3 := fun _ => true

/-- The pairs `{1, 2}`, `{2, 3}` and `{1, 3}` of the paper. -/
abbrev pairs : Fin 3 → VertexSet 3 := fun i =>
  if i.val = 0 then pair 0 1 else if i.val = 1 then pair 1 2 else pair 0 2

/-- Figure 12(a): the single bidirected facet `{1, 2, 3}`. -/
abbrev threeWay : MDAG 3 := bidirectedGraph allThree fun _ : Fin 1 => allThree

/-- Figure 12(b): the bidirected facets `{1, 2}`, `{2, 3}` and `{1, 3}`. -/
abbrev pairwise : MDAG 3 := bidirectedGraph allThree pairs

/-- Example 6.6: one latent vertex `3` whose children are the observed vertices. -/
def oneLatent : DAG 4 where
  edge u v := decide (u.val = 3 ∧ v.val < 3)
  rank v := if v.val = 3 then 0 else 1
  edge_increases := by decide

/-- Example 6.6: three latent vertices, each with a pair of observed children. -/
def threeLatents : DAG 6 where
  edge u v := decide ((u.val = 3 ∧ (v.val = 0 ∨ v.val = 1)) ∨
    (u.val = 4 ∧ (v.val = 1 ∨ v.val = 2)) ∨ (u.val = 5 ∧ (v.val = 0 ∨ v.val = 2)))
  rank v := if v.val < 3 then 1 else 0
  edge_increases := by decide

/-! ## The facets -/

theorem threeWay_listsFacets : threeWay.ListsFacets fun _ : Fin 1 => allThree :=
  listsFacets_bidirectedGraph _ _ (by decide) (by decide) (by decide)

theorem pairwise_listsFacets : pairwise.ListsFacets pairs :=
  listsFacets_bidirectedGraph _ _ (by decide) (by decide) (by decide)

theorem threeWay_facet : threeWay.IsFacet allThree := by decide

theorem pairwise_facets : ∀ i, pairwise.IsFacet (pairs i) := by decide

theorem pairwise_lacks_three_way_face : ¬ pairwise.face allThree := by decide

/-! ## Proposition 4.9(b) for the two latent DAGs -/

theorem oneLatent_eq_canonical :
    ofDAG oneLatent = threeWay.canonical fun _ : Fin 1 => allThree :=
  ofDAG_eq_canonical (n := 3) (k := 1) oneLatent threeWay _ (fun _ => rfl) (by decide)

theorem threeLatents_eq_canonical : ofDAG threeLatents = pairwise.canonical pairs :=
  ofDAG_eq_canonical (n := 3) (k := 3) threeLatents pairwise _ (fun _ => rfl) (by decide)

/-- The latent projection of `oneLatent` onto the observed vertices is Figure 12(a). -/
theorem oneLatent_projection : (ofDAG oneLatent).project (observed 3 1) = threeWay.lift 1 := by
  rw [oneLatent_eq_canonical]
  exact project_canonical threeWay _ threeWay_listsFacets

/-- The latent projection of `threeLatents` onto the observed vertices is Figure 12(b). -/
theorem threeLatents_projection :
    (ofDAG threeLatents).project (observed 3 3) = pairwise.lift 3 := by
  rw [threeLatents_eq_canonical]
  exact project_canonical pairwise pairs pairwise_listsFacets

/-! ## Same ADMG, different mDAGs -/

/-- The ADMG with no directed edges and the bidirected triangle. -/
def triangle : MixedGraph 3 := MixedGraph.ofArcs [] [(0, 1), (1, 2), (0, 2)]

/-- Both mDAGs have the bidirected triangle as their ADMG. -/
theorem admg_is_triangle : ∀ u v : Fin 3,
    (threeWay.edge u v ↔ triangle.edge u false v true = true) ∧
    (threeWay.Bidirected u v ↔ triangle.edge u true v true = true) ∧
    (pairwise.edge u v ↔ triangle.edge u false v true = true) ∧
    (pairwise.Bidirected u v ↔ triangle.edge u true v true = true) := by
  decide

theorem same_admg : SameADMG threeWay pairwise where
  vertex _ := rfl
  edge _ _ := Iff.rfl
  bidirected := by decide

/-- The two mDAGs differ in the face `{1, 2, 3}`. -/
theorem threeWay_ne_pairwise : threeWay ≠ pairwise := by
  intro same
  have face : threeWay.face allThree := by decide
  rw [same] at face
  exact pairwise_lacks_three_way_face face

/-- Figure 12(b) is an edge complex, so `eq_of_sameADMG` applies to it. -/
theorem pairwise_edgeComplex : pairwise.EdgeComplex := by
  have small : ∀ (i x y z : Fin 3), pairs i x = true → pairs i y = true → pairs i z = true →
      x = y ∨ x = z ∨ y = z := by decide
  rintro B ⟨_, _, atMostOne | ⟨i, covered⟩⟩ x y z inX inY inZ
  · exact .inl (atMostOne x y inX inY)
  · exact small i x y z (covered x inX) (covered y inY) (covered z inZ)

/-- Figure 12(b) is the only edge complex with the ADMG of Figure 12(a): an
mDAG whose faces have at most two vertices cannot represent Figure 12(a). -/
theorem edgeComplex_eq_pairwise {H : MDAG 3} (edgeComplex : H.EdgeComplex)
    (same : SameADMG H threeWay) : H = pairwise :=
  eq_of_sameADMG edgeComplex pairwise_edgeComplex (same.trans same_admg)

/-- Figure 12(a) is not an edge complex, which is why `eq_of_sameADMG` does not apply. -/
theorem threeWay_not_edgeComplex : ¬ threeWay.EdgeComplex := by
  intro edgeComplex
  have face : threeWay.face allThree := by decide
  have distinct := edgeComplex allThree face 0 1 2 rfl rfl rfl
  revert distinct
  decide

/-! ## Direct evaluation of the two projections -/

/-- The observed vertices of `oneLatent` share a hidden common cause. -/
theorem oneLatent_projection_three_way :
    ((ofDAG oneLatent).project (observed 3 1)).face (observed 3 1) := by
  decide

/-- The observed vertices of `threeLatents` do not share a hidden common cause. -/
theorem threeLatents_projection_no_three_way :
    ¬ ((ofDAG threeLatents).project (observed 3 3)).face (observed 3 3) := by
  decide

/-- Both projections have no directed edges, and Verma's bidirected edges
join every two distinct observed vertices. -/
theorem projections_same_triangle :
    (∀ u v : Fin 4, ¬ ((ofDAG oneLatent).project (observed 3 1)).edge u v ∧
      (((ofDAG oneLatent).project (observed 3 1)).Bidirected u v ↔
        u ≠ v ∧ u.val < 3 ∧ v.val < 3)) ∧
    (∀ u v : Fin 6, ¬ ((ofDAG threeLatents).project (observed 3 3)).edge u v ∧
      (((ofDAG threeLatents).project (observed 3 3)).Bidirected u v ↔
        u ≠ v ∧ u.val < 3 ∧ v.val < 3)) := by
  decide

end

end OpenCausalScience.Papers.Evans2016.Figure12
