module
public import OpenCausalScience.Papers.HuEvans2020.AncestralProjection
public import OpenCausalScience.Papers.TianPearl2003.IdentifyReachability

/-! The ancestor relation in the Hu and Evans (2020) projection.
Each original arrow remains and each added arrow joins an existing
ancestor and descendant. Bidirected edges join incomparable vertices. -/

namespace OpenCausalScience.Papers.HuEvans2020.ProjectionAncestry

open AncestralProjection
open TianPearl2003.IdentifyRecurrence
open TianPearl2003.IdentifyReachability

@[expose] public section

variable {n : Nat}

private theorem projected_arrow_iff (G : MixedGraph n) (u v : Fin n) :
    (project G).edge u false v true = true ↔ u ∈ singletonTail G v := by
  simp only [project, MixedGraph.ofArcs, MixedGraph.graphEdge, Bool.and_eq_true,
    bne_iff_ne, List.contains_iff_mem, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨_, w, a, tail, eq⟩
    cases eq
    exact tail
  · intro tail
    have different : u ≠ v := by
      have inside := (List.mem_filter.mp tail).2
      exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp inside).1
    exact ⟨different, v, u, tail, rfl⟩

private theorem seed_in_district (G : MixedGraph n) (v : Fin n) :
    v ∈ district G (ancestors G (List.finRange n) [v]) v := by
  have inAncestors := (mem_ancestors_iff G (List.finRange n) [v] v).mpr
    (.seed (List.mem_finRange v) (by simp))
  exact (mem_district_iff G _ v v).mpr (.seed inAncestors (by simp))

theorem original_arrow_preserved (G : MixedGraph n) (u v : Fin n)
    (edge : G.edge u false v true = true) : (project G).edge u false v true = true := by
  apply (projected_arrow_iff G u v).mpr
  have different : u ≠ v := by
    intro same
    subst v
    rw [G.loop_free] at edge
    contradiction
  exact List.mem_filter.mpr ⟨List.mem_finRange u, Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr different,
    Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨v, seed_in_district G v, edge⟩))⟩⟩

theorem projected_arrow_respects_ancestry (G : MixedGraph n) (u v : Fin n)
    (edge : (project G).edge u false v true = true) :
    u ∈ ancestors G (List.finRange n) [v] := by
  have tail := (projected_arrow_iff G u v).mp edge
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp tail).2).2 with within | parent
  · exact ((mem_district_iff G _ v u).mp (List.contains_iff_mem.mp within)).in_current
  · obtain ⟨w, inDistrict, arrow⟩ := List.any_eq_true.mp parent
    have within := ((mem_district_iff G _ v w).mp inDistrict).in_current
    exact ancestors_closed_under_parents G _ _ arrow (List.mem_finRange u) within

theorem ancestors_preserved (G : MixedGraph n) (targets : Vertices n) (v : Fin n) :
    v ∈ ancestors (project G) (List.finRange n) targets ↔
      v ∈ ancestors G (List.finRange n) targets := by
  rw [mem_ancestors_iff, mem_ancestors_iff]
  constructor
  · intro reached
    induction reached with
    | seed present root => exact .seed present root
    | @step a b _ present edge ih =>
      have old := (mem_ancestors_iff G (List.finRange n) [a] b).mp
        (projected_arrow_respects_ancestry G b a edge)
      clear edge present
      induction old with
      | @seed q _ root =>
        have same : q = a := by simpa using root
        exact same ▸ ih
      | step _ inside original inductionHypothesis => exact .step inductionHypothesis inside original
  · intro reached
    induction reached with
    | seed present root => exact .seed present root
    | step _ present edge ih => exact .step ih present (original_arrow_preserved G _ _ edge)

private theorem head_incomparable (G : MixedGraph n) (u v : Fin n)
    (head : twoVertexHead G u v = true) :
    u ∉ ancestors G (List.finRange n) [v] ∧ v ∉ ancestors G (List.finRange n) [u] := by
  simp only [twoVertexHead, Bool.and_eq_true, Bool.not_eq_true'] at head
  exact ⟨fun mem => Bool.false_ne_true (head.1.2.symm.trans (List.contains_iff_mem.mpr mem)),
    fun mem => Bool.false_ne_true (head.1.1.2.symm.trans (List.contains_iff_mem.mpr mem))⟩

theorem bidirected_joins_incomparable (G : MixedGraph n) (u v : Fin n)
    (edge : (project G).edge u true v true = true) :
    u ∉ ancestors (project G) (List.finRange n) [v] ∧
      v ∉ ancestors (project G) (List.finRange n) [u] := by
  rw [ancestors_preserved, ancestors_preserved]
  simp only [project, MixedGraph.ofArcs, MixedGraph.graphEdge, Bool.and_eq_true, Bool.or_eq_true,
    List.contains_iff_mem, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter,
    List.mem_map] at edge
  rcases edge.2 with ⟨v', w, head, equal⟩ | ⟨u', w, head, equal⟩
  · obtain ⟨sameU, sameV⟩ := Prod.mk.inj equal
    rw [sameU, sameV] at head
    exact head_incomparable G u v head
  · obtain ⟨sameV, sameU⟩ := Prod.mk.inj equal
    rw [sameU, sameV] at head
    exact (head_incomparable G v u head).symm

end
end OpenCausalScience.Papers.HuEvans2020.ProjectionAncestry
