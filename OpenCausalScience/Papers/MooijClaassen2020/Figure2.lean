module
public import OpenCausalScience.Graph.SigmaSeparation

/-! # Figure 2 and acyclification

The first three panels of Mooij and Claassen (2020), Figure 2, give a cyclic
directed mixed graph and two acyclifications. Vertex numbers are indexed
from zero in Lean.

Source: https://proceedings.mlr.press/v124/m-mooij20a/m-mooij20a.pdf#page=5
-/

namespace OpenCausalScience.Papers.MooijClaassen2020.Figure2

@[expose] public section

def fromEdges (arcs bidirected : List (Fin 10 × Fin 10)) : MixedGraph 10 where
  edge u a v b := if u = v then false else
    match a, b with
    | false, false => false
    | false, true => arcs.contains (u, v)
    | true, false => arcs.contains (v, u)
    | true, true => bidirected.contains (u, v) || bidirected.contains (v, u)
  symmetric := by
    intro u a v b
    by_cases eq : u = v
    · simp [eq]
    · have ne : v ≠ u := Ne.symm eq
      cases a <;> cases b <;> simp [eq, ne, Bool.or_comm]
  loop_free := by simp
  no_arrow_of_undirected := by
    intro u v _ _ h
    by_cases eq : u = v <;> simp [eq] at h

def cyclic : MixedGraph 10 :=
  fromEdges [(9, 0), (7, 1), (8, 1), (1, 3), (2, 3), (3, 5), (5, 4), (4, 2), (5, 6)]
    [(0, 2)]

def externalArcs : List (Fin 10 × Fin 10) :=
  [(9, 0), (7, 1), (8, 1), (1, 2), (1, 3), (1, 4), (1, 5), (5, 6)]

def externalBidirected : List (Fin 10 × Fin 10) :=
  [(0, 2), (0, 3), (0, 4), (0, 5)]

def componentPairs : List (Fin 10 × Fin 10) :=
  [(2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]

def canonical : MixedGraph 10 :=
  fromEdges externalArcs (externalBidirected ++ componentPairs)

def alternative : MixedGraph 10 :=
  fromEdges (externalArcs ++ componentPairs) externalBidirected

def cycleVertices : List (Fin 10) := [2, 3, 4, 5]

def components (G : MixedGraph 10) : List (List (Fin 10)) :=
  (List.finRange 10).map fun v =>
    (List.finRange 10).filter (MixedGraph.sameSCCBool G.directedAncestors v)

theorem directed_components :
    components cyclic =
      [[0], [1], cycleVertices, cycleVertices, cycleVertices, cycleVertices, [6], [7], [8], [9]] ∧
    components canonical = (List.finRange 10).map (fun v => [v]) ∧
    components alternative = (List.finRange 10).map (fun v => [v]) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply beq_iff_eq.mp <;> cbv

/-- Both acyclic panels copy the external arrows entering the cycle to all
four of its vertices. Bidirected incidence is copied to the entire component
at each endpoint. Each pair within the cycle is adjacent in both panels. -/
def hasAcyclificationEdges (candidate : MixedGraph 10) : Bool :=
  let same := MixedGraph.sameSCCBool cyclic.directedAncestors
  let vertices := List.finRange 10
  vertices.all fun u => vertices.all fun v =>
    if u == v then true
    else if same u v then
      candidate.edge u false v true || candidate.edge u true v false || candidate.edge u true v true
    else
      (candidate.edge u false v true ==
        vertices.any (fun w => same w v && cyclic.edge u false w true)) &&
      (candidate.edge u true v true ==
        vertices.any (fun a => same a u && vertices.any (fun b => same b v && cyclic.edge a true b true)))

theorem acyclification_edges :
    hasAcyclificationEdges canonical = true ∧ hasAcyclificationEdges alternative = true := by
  apply of_decide_eq_true
  cbv

def mask (vertices : List (Fin 10)) : Fin 10 → Bool := vertices.contains

def separates (test : MixedGraph 10 → (Fin 10 → Bool) → (Fin 10 → Bool) →
    (Fin 10 → Bool) → Bool) (G : MixedGraph 10) (x y : Fin 10) (z : List (Fin 10)) : Bool :=
  test G (mask [x]) (mask [y]) (mask z)

def agrees (x y : Fin 10) (z : List (Fin 10)) (expected : Bool) : Prop :=
  separates MixedGraph.sigmaSeparated cyclic x y z = expected ∧
  separates MixedGraph.mSeparated canonical x y z = expected ∧
  separates MixedGraph.mSeparated alternative x y z = expected

section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Singleton queries exercise a collider and its descendant, blocking
outside the cycle, and remaining connected through the cycle. -/
theorem separation_queries :
    agrees 7 8 [] true ∧ agrees 7 8 [1] false ∧ agrees 7 8 [6] false ∧
    agrees 7 6 [1] true ∧ agrees 7 6 [3] false ∧ agrees 7 6 [5] true ∧
    agrees 9 6 [] true ∧ agrees 9 6 [0] false ∧
    agrees 0 1 [] true ∧ agrees 0 1 [2] false := by
  unfold agrees
  repeat' apply And.intro
  all_goals cbv

/-- In the cyclic input, conditioning on X3, X4 and X5 distinguishes
d-separation from σ-separation for X1 and X6. Both acyclifications give the
same answer as σ-separation in the cyclic input. -/
theorem conditioning_inside_cycle :
    separates MixedGraph.mSeparated cyclic 0 5 [2, 3, 4] = true ∧
    agrees 0 5 [2, 3, 4] false := by
  unfold agrees
  repeat' apply And.intro
  all_goals cbv

end
end
end OpenCausalScience.Papers.MooijClaassen2020.Figure2
