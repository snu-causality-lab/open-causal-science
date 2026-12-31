module
public import OpenCausalScience.Graph.DirectedMixedGraph
public import OpenCausalScience.Graph.MixedSeparationExecutable
public import OpenCausalScience.Papers.ClaassenMooij2023.CMAGSkeleton
public import OpenCausalScience.Papers.ClaassenMooij2023.UncoveredPaths

/-! # Cyclic d-separation from Figures 1–3

The input arrows of the published examples are represented separately
from their CMAG adjacency. The vertex order in every example is alphabetical.
Source: https://arxiv.org/abs/2309.03092v1
-/

namespace OpenCausalScience.Papers.ClaassenMooij2023.Examples

open MokhtarianEtAl2023.CyclicExperimentDesign (DirectedReach)
open CMAGSkeleton UncoveredPaths

@[expose] public section

def figure1Left : MixedGraph 4 := .ofArcs [(0, 2), (1, 3), (2, 3), (3, 2)] []

def figure1Right : MixedGraph 4 := .ofArcs [(0, 3), (1, 2), (2, 3), (3, 2)] []

/-- Conditioning on C opens A--B in both representatives, while
conditioning on C and D blocks it again. -/
theorem figure1_separations :
    figure1Left.mSeparated (· == 0) (· == 1) (· == 2) = false ∧
    figure1Right.mSeparated (· == 0) (· == 1) (· == 2) = false ∧
    figure1Left.mSeparated (· == 0) (· == 1) (MixedGraph.vertices [2, 3]) = true ∧
    figure1Right.mSeparated (· == 0) (· == 1) (MixedGraph.vertices [2, 3]) = true := by
  exact ⟨by cbv, by cbv, by cbv, by cbv⟩

/-- A and D in the left graph are virtually adjacent through their common
child C. Algorithm 1 emits A → D from the same witness. -/
theorem figure1_virtual_adjacency :
    VirtuallyAdjacent (fun u v => figure1Left.edge u false v true = true) 0 3 ∧
    EmittedArrow (fun u v => figure1Left.edge u false v true = true) 0 3 := by
  have noEnter : ∀ u : Fin 4, figure1Left.edge u false 0 true = false := by decide
  have keepOut {u v : Fin 4}
      (path : DirectedReach (fun a b => figure1Left.edge a false b true = true) u v)
      (outside : u ≠ 0) : v ≠ 0 := by
    induction path with
    | refl _ => exact outside
    | @step u w v first _ ih =>
      apply ih
      intro eq
      subst w
      exact Bool.noConfusion ((noEnter u).symm.trans first)
  refine ⟨⟨by unfold Adjacent; decide, 2, rfl, rfl, .inr (.step rfl (.refl 3))⟩, 2, rfl, ?_, ?_⟩
  · exact fun path => (keepOut path (by decide)) rfl
  · exact .inr ⟨rfl, .step rfl (.refl 3)⟩

/-- Figure 2's CMAG skeleton, with virtual adjacencies included. -/
def figure2Adjacent (a b : Fin 6) : Prop :=
  let pairs : List (Fin 6 × Fin 6) :=
    [(0, 2), (0, 3), (0, 4), (1, 4), (1, 5), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)]
  (pairs.contains (a, b) || pairs.contains (b, a)) = true

def figure2Component (a : Fin 6) : Prop := 2 ≤ a.val

/-- Lemma 2 recovers the u-structure entry A → D using A--D--F--B.
The SCC search takes D--F and keeps F because A and F are nonadjacent. -/
theorem figure2_uncovered_u_structure :
    ∃ tail, UncoveredPath figure2Adjacent
      (fun v => v = 0 ∨ EntryAllowed figure2Adjacent figure2Component 0 3 1 v)
      0 (3 :: tail) 1 := by
  apply (reachable_iff_uncovered_through_entry figure2Adjacent figure2Component
    (x := 0) (z := 3) (y := 1) rfl (by decide) (by decide)
    (by unfold figure2Component; decide) (by unfold figure2Adjacent; decide)).mp
  exact .step (b := 5) ⟨rfl, .inr (.inr ⟨by unfold figure2Component; decide,
    by unfold figure2Adjacent; decide⟩)⟩ (.step (b := 1) ⟨rfl, .inr (.inl rfl)⟩ (.refl 1))

def figure3 : MixedGraph 6 :=
  .ofArcs [(0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (3, 2), (3, 4), (4, 5), (5, 4)] []

/-- Figure 3 has an arrow between the two cycle groups. The reverse
ancestry fails because E and F have no arrows leaving their component. -/
theorem figure3_orientation_between_cycles :
    EmittedArrow (fun u v => figure3.edge u false v true = true) 3 4 ∧
    DirectedReach (fun u v => figure3.edge u false v true = true) 3 4 ∧
    ¬ DirectedReach (fun u v => figure3.edge u false v true = true) 4 3 := by
  have closed : ∀ u v : Fin 6, 4 ≤ u.val →
      figure3.edge u false v true = true → 4 ≤ v.val := by decide +kernel
  have stays {u v : Fin 6}
      (path : DirectedReach (fun a b => figure3.edge a false b true = true) u v)
      (inside : 4 ≤ u.val) : 4 ≤ v.val := by
    induction path with
    | refl _ => exact inside
    | step edge _ ih => exact ih (closed _ _ inside edge)
  have notBack : ¬ DirectedReach (fun u v => figure3.edge u false v true = true) 4 3 :=
    fun path => (by decide : ¬ 4 ≤ (3 : Fin 6).val) (stays path (by decide))
  have arrow : EmittedArrow (fun u v => figure3.edge u false v true = true) 3 4 :=
    ⟨4, rfl, notBack, .inl rfl⟩
  exact ⟨arrow, emitted_arrow_ancestry arrow⟩

end

end OpenCausalScience.Papers.ClaassenMooij2023.Examples
