module
public import OpenCausalScience.Graph.SigmaSeparation

/-! # Consolidated districts in directed mixed graphs

Forré and Mooij, UAI proceedings (2020), Definition 9.1. A consolidated
district follows both bidirected edges and directed strongly connected
components. These sets are used by the cyclic identification algorithm.
https://proceedings.mlr.press/v115/forre20a/forre20a.pdf#page=8
-/

namespace OpenCausalScience.Papers.ForreMooij2020.ConsolidatedDistrict

open MixedGraph

@[expose] public section

variable {n : Nat}

def ConsolidatedStep (G : MixedGraph n) (u v : Fin n) : Prop :=
  G.edge u true v true = true ∨ G.sameSCC u v

def SameConsolidatedDistrict (G : MixedGraph n) (u v : Fin n) : Prop :=
  Reach (ConsolidatedStep G) u v

/-- Search the finite vertex set using bidirected edges and SCC membership. -/
def consolidatedDistrict (G : MixedGraph n) (u : Fin n) : List (Fin n) :=
  let vertices := List.finRange n
  let ancestors := Vector.ofFn G.directedAncestors
  let same := sameSCCBool (fun v => ancestors[v.val])
  exploreStack (fun v => vertices.filter (fun w => G.edge v true w true || same v w))
    vertices [u]

/-- The finite search finds exactly the vertices in Definition 9.1. -/
theorem mem_consolidatedDistrict_iff (G : MixedGraph n) (u v : Fin n) :
    v ∈ consolidatedDistrict G u ↔ SameConsolidatedDistrict G u v := by
  have cached : (fun w : Fin n => (Vector.ofFn G.directedAncestors)[w.val]) =
      G.directedAncestors := by
    funext w
    exact Vector.getElem_ofFn w.isLt
  let next := fun a : Fin n =>
    (List.finRange n).filter (fun b => G.edge a true b true || sameSCCBool G.directedAncestors a b)
  have steps : (fun a b => b ∈ next a) = ConsolidatedStep G := by
    funext a b
    apply propext
    simp [next, ConsolidatedStep, sameSCCBool_iff]
  unfold consolidatedDistrict SameConsolidatedDistrict
  simp only [cached]
  change v ∈ exploreStack next (List.finRange n) [u] ↔ Reach (ConsolidatedStep G) u v
  rw [mem_exploreStack_iff List.mem_finRange, steps]
  simp

private theorem reach_trans {α : Type} {R : α → α → Prop} {u v w : α}
    (first : Reach R u v) (second : Reach R v w) : Reach R u w := by
  induction second with
  | refl => exact first
  | extend _ step ih => exact .extend ih step

private theorem step_symm {G : MixedGraph n} {u v : Fin n}
    (step : ConsolidatedStep G u v) : ConsolidatedStep G v u := by
  rcases step with edge | ⟨forward, reverse⟩
  · exact .inl ((G.symmetric u true v true).symm.trans edge)
  · exact .inr ⟨reverse, forward⟩

/-- Consolidated districts form equivalence classes, including in cyclic DMGs. -/
theorem same_consolidated_district_equivalence (G : MixedGraph n) :
    Equivalence (SameConsolidatedDistrict G) where
  refl x := .refl x
  symm := by
    intro u v reached
    induction reached with
    | refl => exact .refl _
    | extend _ move ih =>
      exact reach_trans (.extend (.refl _) (step_symm move)) ih
  trans := reach_trans

/-- A vertex reachable from both seeds forces their districts to have the
same members. -/
theorem same_members_of_shared_vertex {G : MixedGraph n} {u v w : Fin n}
    (fromFirst : w ∈ consolidatedDistrict G u) (fromSecond : w ∈ consolidatedDistrict G v) :
    ∀ a, a ∈ consolidatedDistrict G u ↔ a ∈ consolidatedDistrict G v := by
  have eq := same_consolidated_district_equivalence G
  have same := eq.trans ((mem_consolidatedDistrict_iff G u w).mp fromFirst)
    (eq.symm ((mem_consolidatedDistrict_iff G v w).mp fromSecond))
  intro a
  simp only [mem_consolidatedDistrict_iff]
  exact ⟨eq.trans (eq.symm same), eq.trans same⟩

end

end OpenCausalScience.Papers.ForreMooij2020.ConsolidatedDistrict
