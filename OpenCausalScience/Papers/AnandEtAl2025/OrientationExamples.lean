module
public import OpenCausalScience.Graph.DirectedMixedGraph
public import OpenCausalScience.Graph.MixedSeparationExecutable
public import OpenCausalScience.Papers.AnandEtAl2023.ClusterQuotient

/-! Figure 4 and two finite DAGs for the observable premises of CLOC R0 and R5.
Source: Anand et al., NeurIPS 2025, Definitions 2 and 6 and Algorithms 2–3.
https://proceedings.neurips.cc/paper_files/paper/2025/file/7d998ff3e6ecce821986c9dd876be9bc-Paper-Conference.pdf
-/

namespace OpenCausalScience.Papers.AnandEtAl2025.OrientationExamples

@[expose] public section

open OpenCausalScience.Papers.AnandEtAl2023.ClusterQuotient (crossBlockEdges)

def separated {n k : Nat} (block : Fin n → Fin k)
    (arrows : List (Fin n × Fin n)) (x y : Fin k) (conditioning : List (Fin k)) : Bool :=
  (MixedGraph.ofArcs arrows []).mSeparated
    (fun v => block v == x) (fun v => block v == y) (fun v => conditioning.contains (block v))

def forward {n : Nat} (arrows : List (Fin n × Fin n)) : Bool :=
  arrows.all fun (u, v) => decide (u < v)

def adjacent {n : Nat} (arrows : List (Fin n × Fin n)) (x y : Fin n) : Bool :=
  arrows.contains (x, y) || arrows.contains (y, x)

namespace Figure4A

-- The published diagram has Z₃ → Y₁. Both Z₁ and Z₃ point into Z₂.
def arrows : List (Fin 8 × Fin 8) :=
  [(0, 1), (1, 3), (2, 3), (2, 4), (3, 5), (0, 6), (4, 6), (6, 7)]

-- Cluster order X, Z, Y, W, R, Q.
def block (v : Fin 8) : Fin 6 := ([0, 1, 1, 1, 2, 3, 4, 5] : List (Fin 6)).get v

def quotient := crossBlockEdges block arrows

theorem figure4a_quotient :
    quotient = [(0, 1), (1, 2), (1, 3), (0, 4), (2, 4), (4, 5)] ∧
      forward arrows = true ∧ forward quotient = true := by decide +kernel

theorem figure4a_r0_and_r5_contrasts :
    separated block arrows 0 2 [] = true ∧
    separated block arrows 0 2 [4] = false ∧
    separated block arrows 0 2 [1] = true ∧
    separated block arrows 0 2 [3] = false := by cbv

end Figure4A

namespace R0Witness

-- Microvertex order x, f, c, z₁, z₂, z₃, z₄, y.
def arrows : List (Fin 8 × Fin 8) :=
  [(0, 2), (1, 2), (1, 7), (2, 3), (4, 7), (0, 5), (1, 6)]

-- Cluster order X, F, C, Z, Y.
def block (v : Fin 8) : Fin 5 := ([0, 1, 2, 3, 3, 3, 3, 4] : List (Fin 5)).get v

def quotient := crossBlockEdges block arrows

/-- All arrows go forward in the chosen orders. X–Z–Y is unshielded and
its true quotient contains Z → Y. -/
theorem r0_quotient_and_unshielded_triplet :
    forward arrows = true ∧ forward quotient = true ∧
    adjacent quotient 0 3 = true ∧ adjacent quotient 3 4 = true ∧
    adjacent quotient 0 4 = false ∧ quotient.contains (3, 4) = true ∧
    quotient.contains (4, 3) = false := by decide +kernel

/-- The empty separating set is eligible for Algorithm 2. Adding all of Z
opens X → C ← F → Y via C → z₁. -/
theorem r0_observational_premise :
    separated block arrows 0 4 [] = true ∧
    separated block arrows 0 4 [3] = false := by cbv

end R0Witness

namespace R5Witness

-- Microvertex order x, y, h, w₁, w₂, z₁, z₂, z₃.
def arrows : List (Fin 8 × Fin 8) :=
  [(0, 2), (1, 2), (2, 3), (4, 7), (0, 5), (1, 6)]

-- Cluster order X, Y, H, W, Z.
def block (v : Fin 8) : Fin 5 := ([0, 1, 2, 3, 3, 4, 4, 4] : List (Fin 5)).get v

def quotient := crossBlockEdges block arrows

/-- The true quotient has W → Z and no outgoing edge from Z. In
particular W fails Definition 6's requirement that a marked block
be a child of Z. -/
theorem r5_quotient_and_adjacencies :
    forward arrows = true ∧ forward quotient = true ∧
    adjacent quotient 0 4 = true ∧ adjacent quotient 1 4 = true ∧
    adjacent quotient 0 3 = false ∧ adjacent quotient 1 3 = false ∧
    quotient.contains (3, 4) = true ∧
    (quotient.filter fun (u, _) => u == 4) = [] := by decide +kernel

/-- Algorithm 2's never-connecting contrast for X–Z–Y and Algorithm 3's
observational test with D = {W}. Conditioning on W activates the collider
in H through h → w₁. -/
theorem r5_observational_premise :
    separated block arrows 0 1 [] = true ∧
    separated block arrows 0 1 [4] = true ∧
    separated block arrows 0 1 [3] = false := by cbv

/-- The only smallest separators of (X,W), (Y,W), and (H,Z) are
{H}, {H}, and {X,Y}, respectively. -/
theorem r5_smallest_separators :
    separated block arrows 0 3 [2] = true ∧
    separated block arrows 1 3 [2] = true ∧
    separated block arrows 2 4 [0, 1] = true ∧
    ([[], [1], [4]] : List (List (Fin 5))).all
      (fun s => !(separated block arrows 0 3 s)) = true ∧
    ([[], [0], [4]] : List (List (Fin 5))).all
      (fun s => !(separated block arrows 1 3 s)) = true ∧
    ([[], [0], [1], [3], [0, 3], [1, 3]] : List (List (Fin 5))).all
      (fun s => !(separated block arrows 2 4 s)) = true := by cbv

/-- For the unshielded triples containing Z–W, the separators {H} for
(X,W) and (Y,W), and {X,Y} for (H,Z), stay separating on adding the
respective center. -/
theorem r5_edge_kept_by_r0_contrasts :
    separated block arrows 0 3 [2, 4] = true ∧
    separated block arrows 1 3 [2, 4] = true ∧
    separated block arrows 2 4 [0, 1] = true ∧
    separated block arrows 2 4 [0, 1, 3] = true := by cbv

end R5Witness
end
end OpenCausalScience.Papers.AnandEtAl2025.OrientationExamples
