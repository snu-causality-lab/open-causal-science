import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvisibleMAGBowProjection
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGVisibleColliderTransfer
import Batteries.Tactic.OpenPrivate

/-! Two successive invisible directed edges in a MAG have
an invisible directed shortcut, as in R-42 supplementary Lemma 6. -/

namespace CtfLean.PAGInvisibleArrowComposition

open BowDownward LatentProjection MaximalProjectionCompletion
open InvisibleMAGBow InvisibleMAGBowProjection PAGVisibleColliderTransfer

open private walk_of_collider_path walk_to_internal_member from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvisibleMAGBowProjection
open private collider_vertices from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGVisibleColliderTransfer
open private invisible_walk_gives_adjacency from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvisibleMAGBow

variable {V : Type} {mag : Diagram V}

private theorem distinct_of_directed_edge (valid : BaseMAG mag) {a b : V}
    (edge : mag.directed a b) : a ≠ b := by
  intro same
  subst b
  exact valid.acyclic a a edge (.refl a)

theorem invisible_arrows_compose (valid : BaseMAG mag) {a b c : V}
    (ab : InvisibleDirectedEdge mag a b) (bc : InvisibleDirectedEdge mag b c) :
    InvisibleDirectedEdge mag a c := by
  have reach : Ancestor mag.directed a c := .tail (.tail (.refl _) ab.1) bc.1
  have ac : a ≠ c := by
    intro same
    subst c
    exact valid.acyclic a b ab.1 (.tail (.refl _) bc.1)
  have shortcut : mag.directed a c := by
    have adj := bc.2 a ac false [] (.single (distinct_of_directed_edge valid ab.1)
      (.inl ⟨rfl, rfl, ab.1⟩))
    rcases adj with forward | reverse | pair
    · exact forward
    · exact (valid.acyclic c a reverse reach).elim
    · exact ((valid.ancestral a c pair).1 reach).elim
  refine ⟨shortcut, ?_⟩
  intro s outside firstMark inside candidate
  classical
  apply Classical.byContradiction
  intro separated
  have notB : s ≠ b := by
    intro same
    subst s
    exact separated (.inl bc.1)
  have simple := collider_vertices candidate
  obtain ⟨sNotInsideOrEnd, restSimple⟩ := List.nodup_cons.mp simple.1
  have notA : s ≠ a := by
    intro same
    subst s
    exact sNotInsideOrEnd (List.mem_append.mpr (.inr (by simp)))
  have noAInOriginal : a ∉ inside := by
    intro inList
    have disjoint := (List.nodup_append.mp restSimple).2.2
    exact disjoint a inList a (by simp) rfl
  let path : ColliderWalk mag (fun x => mag.directed x c) s firstMark a true inside :=
    walk_of_collider_path candidate
  have noBInOriginal : b ∉ inside := by
    intro held
    obtain ⟨_, _, before⟩ := walk_to_internal_member path held
    exact separated (invisible_walk_gives_adjacency bc notB outside before)
  have noPair (v : V) (held : v ∈ inside) : ¬ Spouses mag v b := by
    intro paired
    obtain ⟨parent, _, before⟩ := walk_to_internal_member path held
    have toB := before.join rfl parent (.single (.inr (.inr ⟨rfl,rfl,paired⟩)))
    exact separated (invisible_walk_gives_adjacency bc notB outside toB)
  obtain ⟨_, adjacent⟩ :=
    invisible_prefix_parents valid path rfl notA noAInOriginal b ab notB noBInOriginal noPair
  rcases adjacent with parent | paired
  · exact separated (bc.2 s outside false [] (.single notB (.inl ⟨rfl,rfl,parent⟩)))
  · exact separated (bc.2 s outside true [] (.single notB (.inr (.inr ⟨rfl,rfl,paired⟩))))

#print axioms invisible_arrows_compose

end CtfLean.PAGInvisibleArrowComposition
