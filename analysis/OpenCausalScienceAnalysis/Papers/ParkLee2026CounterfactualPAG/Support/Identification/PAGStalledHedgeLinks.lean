import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGInvisibleArrowComposition
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.AridInducingPaths

/-! Invisible directed edges and bidirected reachability furnish
the transitive relation used to reach the inner root before trimming. -/

namespace CtfLean.PAGStalledHedgeLinks

open BowDownward LatentProjection MaximalProjectionCompletion AridInducingPaths
open InvisibleMAGBow InvisibleMAGBowProjection PAGInvisibleArrowComposition

open private walk_of_collider_path from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvisibleMAGBowProjection
open private invisible_walk_gives_adjacency from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvisibleMAGBow

variable {V : Type} {mag : Diagram V}

theorem directed_then_invisible_has_directed_shortcut
    (valid : BaseMAG mag) {x y z : V} (forward : mag.directed x y)
    (invisible : InvisibleDirectedEdge mag y z) : mag.directed x z := by
  have different : x ≠ z := by
    intro same
    subst z
    exact valid.acyclic x y forward (.tail (.refl _) invisible.1)
  have edge : x ≠ y := by
    intro same
    subst y
    exact valid.acyclic x x forward (.refl _)
  have route : Ancestor mag.directed x z := .tail (.tail (.refl _) forward) invisible.1
  rcases invisible.2 x different false [] (.single edge (.inl ⟨rfl,rfl,forward⟩)) with
    direct | reverse | pair
  · exact direct
  · exact (valid.acyclic z x reverse route).elim
  · exact ((valid.ancestral x z pair).1 route).elim

private theorem spouse_of_invisible_parent (valid : BaseMAG mag) {x y z : V}
    (spouses : Spouses mag x y) (invisible : InvisibleDirectedEdge mag y z) :
    Spouses mag x z ∨ InvisibleDirectedEdge mag x z := by
  have different : x ≠ z := by
    intro same
    subst z
    exact (valid.ancestral x y spouses).2 (.tail (.refl _) invisible.1)
  have apart : x ≠ y := by
    intro same
    subst y
    exact (valid.ancestral x x spouses).1 (.refl _)
  rcases invisible.2 x different true [] (.single apart (.inr (.inr ⟨rfl,rfl,spouses⟩))) with
    parent | reverse | paired
  · refine .inr ⟨parent, ?_⟩
    intro s notZ mark middle path
    by_cases same : s = y
    · subst s
      exact .inl invisible.1
    exact invisible_walk_gives_adjacency invisible same notZ
      ((walk_of_collider_path path).join rfl parent (.single (.inr (.inr ⟨rfl,rfl,spouses⟩))))
  · exact ((valid.ancestral x y spouses).2 (.tail (.tail (.refl _) invisible.1) reverse)).elim
  · exact .inl paired

/-- Along a bidirected path to an invisible parent, either a spouse
shortcut reaches the child, or the start has an invisible arrow to it. -/
theorem spouse_route_to_invisible_parent (valid : BaseMAG mag) {inside : V → Prop}
    {x y z : V} (route : Ancestor (WithinSpouse mag inside) x y)
    (invisible : InvisibleDirectedEdge mag y z) (childPresent : inside z) :
    Ancestor (WithinSpouse mag inside) x z ∨ InvisibleDirectedEdge mag x z := by
  induction route with
  | refl => exact .inr invisible
  | tail path edge ih =>
    rcases spouse_of_invisible_parent valid edge.2.2 invisible with paired | unseen
    · exact .inl (.tail path ⟨edge.1,childPresent,paired⟩)
    · exact ih unseen

def LinksToDistrict (mag : Diagram V) (inside : V → Prop) (x y : V) : Prop :=
  Ancestor (WithinSpouse mag inside) x y ∨
  ∃ child, inside child ∧ InvisibleDirectedEdge mag x child ∧
    Ancestor (WithinSpouse mag inside) child y

theorem links_to_district_transitive (valid : BaseMAG mag) {inside : V → Prop}
    {x y z : V} (first : LinksToDistrict mag inside x y)
    (last : LinksToDistrict mag inside y z) : LinksToDistrict mag inside x z := by
  rcases first with walk | ⟨child, inChild, invisible, walk⟩
  · rcases last with late | ⟨next, inNext, unseen, later⟩
    · exact .inl (ancestor_trans walk late)
    · rcases spouse_route_to_invisible_parent valid walk unseen inNext with joins | directly
      · exact .inl (ancestor_trans joins later)
      · exact .inr ⟨next,inNext,directly,later⟩
  · rcases last with late | ⟨next, inNext, unseen, later⟩
    · exact .inr ⟨child,inChild,invisible,ancestor_trans walk late⟩
    · rcases spouse_route_to_invisible_parent valid walk unseen inNext with joins | directly
      · exact .inr ⟨child,inChild,invisible,ancestor_trans joins later⟩
      · exact .inr ⟨next,inNext,invisible_arrows_compose valid invisible directly,later⟩

#print axioms directed_then_invisible_has_directed_shortcut
#print axioms spouse_route_to_invisible_parent
#print axioms links_to_district_transitive

end CtfLean.PAGStalledHedgeLinks
