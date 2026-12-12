module
public import OpenCausalScience.Graph.DirectedMixedGraph
public import OpenCausalScience.Graph.SigmaSeparation

/-! Definition 1 and Figure 1 of Anand, Ribeiro, Tian and Bareinboim (AAAI 2023).

The finite projection keeps cross-block edge types separate. Admissibility
is an additional condition on the projected directed edges.
-/

namespace OpenCausalScience.Papers.AnandEtAl2023.ClusterQuotient

open OpenCausalScience
open OpenCausalScience.MixedGraph

@[expose] public section

def crossBlockEdges {n k : Nat} (block : Fin n → Fin k)
    (arcs : List (Fin n × Fin n)) : List (Fin k × Fin k) :=
  (arcs.map fun (u, v) => (block u, block v)).filter fun (a, b) => a != b

theorem mem_cross_block_edges_iff {n k : Nat} (block : Fin n → Fin k)
    (arcs : List (Fin n × Fin n)) (a b : Fin k) :
    (a, b) ∈ crossBlockEdges block arcs ↔
      a ≠ b ∧ ∃ u v, (u, v) ∈ arcs ∧ block u = a ∧ block v = b := by
  simp only [crossBlockEdges, List.mem_filter, List.mem_map, bne_iff_ne]
  constructor
  · rintro ⟨⟨⟨u, v⟩, mem, eq⟩, distinct⟩
    obtain ⟨hu, hv⟩ := Prod.mk.inj eq
    exact ⟨distinct, u, v, mem, hu, hv⟩
  · rintro ⟨distinct, u, v, mem, hu, hv⟩
    exact ⟨⟨(u, v), mem, Prod.ext hu hv⟩, distinct⟩

/-- A mixed graph on the blocks of a supplied map. A surjective map gives
a partition into nonempty blocks. -/
def quotient {n k : Nat} (block : Fin n → Fin k)
    (directed bidirected : List (Fin n × Fin n)) : MixedGraph k :=
  ofArcs (crossBlockEdges block directed) (crossBlockEdges block bidirected)

theorem quotient_directed_edge_iff {n k : Nat} (block : Fin n → Fin k)
    (directed bidirected : List (Fin n × Fin n)) (a b : Fin k) :
    (quotient block directed bidirected).edge a false b true = true ↔
      a ≠ b ∧ ∃ u v, (u, v) ∈ directed ∧ block u = a ∧ block v = b := by
  simp [quotient, ofArcs, graphEdge, mem_cross_block_edges_iff]

theorem quotient_bidirected_edge_iff {n k : Nat} (block : Fin n → Fin k)
    (directed bidirected : List (Fin n × Fin n)) (a b : Fin k) :
    (quotient block directed bidirected).edge a true b true = true ↔
      a ≠ b ∧ ∃ u v, (u, v) ∈ bidirected ∧
        ((block u = a ∧ block v = b) ∨ (block u = b ∧ block v = a)) := by
  simp only [quotient, ofArcs, graphEdge, Bool.and_eq_true, bne_iff_ne,
    Bool.or_eq_true_iff, List.contains_iff_mem, mem_cross_block_edges_iff]
  constructor
  · rintro ⟨distinct, ⟨_, u, v, mem, hu, hv⟩ | ⟨_, u, v, mem, hu, hv⟩⟩
    · exact ⟨distinct, u, v, mem, Or.inl ⟨hu, hv⟩⟩
    · exact ⟨distinct, u, v, mem, Or.inr ⟨hu, hv⟩⟩
  · rintro ⟨distinct, u, v, mem, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · exact ⟨distinct, Or.inl ⟨distinct, u, v, mem, hu, hv⟩⟩
    · exact ⟨distinct, Or.inr ⟨Ne.symm distinct, u, v, mem, hu, hv⟩⟩

-- Microvertices are X, S, Y, A, B, C, D in that order.
def arrows : List (Fin 7 × Fin 7) :=
  [(6, 0), (0, 1), (1, 2), (3, 5), (3, 2), (4, 5), (5, 2)]

def arcs : List (Fin 7 × Fin 7) := [(6, 5), (4, 0), (5, 2)]

-- Macrovertices are X, S/W, Y, Z, followed by D in panel (c).
def blockB (i : Fin 7) : Fin 4 := [(0 : Fin 4), 1, 2, 3, 3, 3, 3][i.val]'i.isLt
def blockC (i : Fin 7) : Fin 5 := [(0 : Fin 5), 1, 2, 3, 1, 3, 4][i.val]'i.isLt
def blockD (i : Fin 7) : Fin 4 := [(0 : Fin 4), 1, 2, 3, 1, 3, 3][i.val]'i.isLt

def panelB : MixedGraph 4 := quotient blockB arrows arcs
def panelC : MixedGraph 5 := quotient blockC arrows arcs
def quotientD : MixedGraph 4 := quotient blockD arrows arcs

def edgeProfile {n : Nat} (G : MixedGraph n) :
    List (Fin n × Fin n) × List (Fin n × Fin n) :=
  let pairs := (List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u, v)
  (pairs.filter fun (u, v) => G.edge u false v true,
    pairs.filter fun (u, v) => decide (u < v) && G.edge u true v true)

def singletonSCCs {n : Nat} (G : MixedGraph n) : Bool :=
  (List.finRange n).all fun u => (List.finRange n).all fun v =>
    u == v || !sameSCCBool G.directedAncestors u v

theorem singleton_sccs_iff {n : Nat} (G : MixedGraph n) :
    singletonSCCs G = true ↔ ∀ u v, G.sameSCC u v → u = v := by
  unfold singletonSCCs
  constructor
  · intro computed u v together
    have row := List.all_eq_true.mp computed u (List.mem_finRange u)
    have cell := List.all_eq_true.mp row v (List.mem_finRange v)
    rcases Bool.or_eq_true_iff.mp cell with equal | apart
    · exact beq_iff_eq.mp equal
    · simp [(sameSCCBool_iff G u v).mpr together] at apart
  · intro singleton
    apply List.all_eq_true.mpr
    intro u _
    apply List.all_eq_true.mpr
    intro v _
    by_cases together : G.sameSCC u v
    · simp [singleton u v together]
    · have apart := Bool.eq_false_iff.mpr fun h => together ((sameSCCBool_iff G u v).mp h)
      simp [apart]

section
set_option maxRecDepth 4096

theorem figure1b_quotient :
    edgeProfile panelB = ([(0, 1), (1, 2), (3, 0), (3, 2)], [(0, 3), (2, 3)]) ∧
    singletonSCCs panelB = true := by
  exact ⟨by cbv, by cbv⟩

theorem figure1c_quotient :
    edgeProfile panelC =
      ([(0, 1), (1, 2), (1, 3), (3, 2), (4, 0)], [(0, 1), (2, 3), (3, 4)]) ∧
    singletonSCCs panelC = true := by
  exact ⟨by cbv, by cbv⟩

/-- Quotient of panel (a) under panel (d)'s caption. In the printed panel,
an additional dashed X↔Z is drawn. -/
theorem figure1d_quotient_and_cycle :
    edgeProfile quotientD =
      ([(0, 1), (1, 2), (1, 3), (3, 0), (3, 2)], [(0, 1), (2, 3)]) ∧
    quotientD.edge 0 false 1 true = true ∧ quotientD.edge 1 false 3 true = true ∧
    quotientD.edge 3 false 0 true = true ∧ singletonSCCs quotientD = false ∧
    quotientD.edge 0 true 3 true = false := by
  exact ⟨by cbv, by cbv, by cbv, by cbv, by cbv, by cbv⟩

theorem figure1b_separation :
    panelB.mSeparated (vertices [1]) (vertices [3]) (vertices [0]) = true ∧
    panelB.mSeparated (vertices [1]) (vertices [3]) (vertices []) = false := by
  exact ⟨by cbv, by cbv⟩

end
end

end OpenCausalScience.Papers.AnandEtAl2023.ClusterQuotient
