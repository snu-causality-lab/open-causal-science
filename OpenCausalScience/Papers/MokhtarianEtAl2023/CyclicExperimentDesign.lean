module
public import Init

/-! # Two-stage experiment design in directed graphs

Mokhtarian, Salehkaleybar, Ghassami, and Kiyavash (JMLR 2023),
Corollary 32, Figure 5, and Examples 5–7. The finite calculation uses
directed reachability in hard-intervention graphs for Stage 1.
-/

namespace OpenCausalScience.Papers.MokhtarianEtAl2023.CyclicExperimentDesign

@[expose] public section

/-- Reflexive directed reachability, allowing cycles in the edge relation. -/
inductive DirectedReach {V : Type u} (edge : V → V → Prop) : V → V → Prop
  | refl (v : V) : DirectedReach edge v v
  | step {a b c : V} : edge a b → DirectedReach edge b c → DirectedReach edge a c

theorem DirectedReach.trans {V : Type u} {edge : V → V → Prop} {a b c : V}
    (ab : DirectedReach edge a b) (bc : DirectedReach edge b c) : DirectedReach edge a c := by
  induction ab with
  | refl => exact bc
  | step edgeAB _ ih => exact .step edgeAB (ih bc)

private theorem reach_of_edge_paths {V : Type u} {first second : V → V → Prop}
    (edgePath : ∀ a b, first a b → DirectedReach second a b)
    {a b : V} (path : DirectedReach first a b) : DirectedReach second a b := by
  induction path with
  | refl v => exact .refl v
  | step edgeAB _ ih => exact (edgePath _ _ edgeAB).trans ih

/-- Corollary 32, given the two edge inclusions of Lemma 30. -/
theorem corollary32_reachability {V : Type u} {trueEdge learnedEdge : V → V → Prop}
    (childIncluded : ∀ a b, trueEdge a b → learnedEdge a b)
    (descendantSupported : ∀ a b, learnedEdge a b → DirectedReach trueEdge a b)
    (a b : V) : DirectedReach learnedEdge a b ↔ DirectedReach trueEdge a b :=
  ⟨reach_of_edge_paths descendantSupported,
    reach_of_edge_paths fun x y edgeXY => .step (childIncluded x y edgeXY) (.refl y)⟩

/-- Vertices lie in the same SCC of the two graphs under the same premises. -/
theorem corollary32_strong_components {V : Type u} {trueEdge learnedEdge : V → V → Prop}
    (childIncluded : ∀ a b, trueEdge a b → learnedEdge a b)
    (descendantSupported : ∀ a b, learnedEdge a b → DirectedReach trueEdge a b)
    (a b : V) :
    (DirectedReach learnedEdge a b ∧ DirectedReach learnedEdge b a) ↔
      (DirectedReach trueEdge a b ∧ DirectedReach trueEdge b a) := by
  rw [corollary32_reachability childIncluded descendantSupported a b,
    corollary32_reachability childIncluded descendantSupported b a]

/-- Equation (5), with low-order bits inspected first. -/
def coloredTargets (vertices : List Nat) (color : Nat → Nat) (width : Nat) :
    List (List Nat) :=
  (List.range width).flatMap fun bit =>
    [vertices.filter fun v => (color v).testBit bit,
     vertices.filter fun v => !(color v).testBit bit]

/-- Hard intervention deletes arrows into the target set. -/
def hardCut (arrows : List (Nat × Nat)) (target : List Nat) : List (Nat × Nat) :=
  arrows.filter fun (_, child) => !target.contains child

/-- Collect vertices reached by at most `fuel` arrows, including the source. -/
def reachedBy (arrows : List (Nat × Nat)) (source : Nat) : Nat → List Nat
  | 0 => [source]
  | fuel + 1 =>
    let previous := reachedBy arrows source fuel
    arrows.foldl (fun reached (parent, child) =>
      if previous.contains parent && !reached.contains child then child :: reached else reached)
      previous

/-- Algorithm 1's graph using the marginal CI characterization of Lemma 29. -/
def stageOneArrows (n : Nat) (arrows adjacencies : List (Nat × Nat))
    (targets : List (List Nat)) : List (Nat × Nat) :=
  (adjacencies ++ adjacencies.map Prod.swap).filter fun (a, b) =>
    targets.any fun target =>
      target.contains a && (reachedBy (hardCut arrows target) a n).contains b

/-- SCCs in first-vertex order for graphs on `0,…,n-1`. -/
def strongComponents (n : Nat) (arrows : List (Nat × Nat)) : List (List Nat) :=
  (List.range n).foldl (fun components a =>
    if components.any (·.contains a) then components else
      let descendants := reachedBy arrows a n
      components ++ [(List.range n).filter fun b =>
        descendants.contains b && (reachedBy arrows b n).contains a]) []

/-- Equation (7), omitting an indexed vertex in each SCC of sufficient size. -/
def liftedTargets (vertices : List Nat) (components : List (List Nat)) : List (List Nat) :=
  let maxSize := components.foldl (fun size component => max size component.length) 0
  (List.range maxSize).map fun index =>
    vertices.filter fun v => components.any fun component =>
      index < component.length && component.contains v && component[index]? != some v

-- The vertex order is X1–X4, Y1–Y4, Z1–Z4. The figure's arrows and its virtual
-- adjacencies are transcribed separately so the experiments cannot supply edges
-- that are already encoded in the observational input.
def figure5Cycles : List (Nat × Nat) :=
  [(0, 1), (1, 2), (2, 3), (3, 0),
   (4, 5), (5, 6), (6, 7), (7, 4),
   (8, 9), (9, 10), (10, 11), (11, 8)]

def figure5Arrows : List (Nat × Nat) :=
  figure5Cycles ++ [(1, 5), (2, 6), (3, 7), (4, 8), (5, 9), (7, 11)]

def figure5Virtual : List (Nat × Nat) :=
  [(1, 4), (2, 5), (3, 6), (5, 8), (4, 11), (7, 10)]

def figure5Color (v : Nat) : Nat :=
  if [1, 3, 9, 11].contains v then 1
  else if [0, 2, 8, 10].contains v then 2
  else if [4, 6].contains v then 3
  else 4

def figure5ColoredTargets : List (List Nat) :=
  coloredTargets (List.range 12) figure5Color 2

theorem figure5_colored_batches : figure5ColoredTargets =
    [[1, 3, 4, 6, 9, 11], [0, 2, 5, 7, 8, 10],
     [0, 2, 4, 6, 8, 10], [1, 3, 5, 7, 9, 11]] := by decide

def figure5ColoredH : List (Nat × Nat) :=
  stageOneArrows 12 figure5Arrows (figure5Arrows ++ figure5Virtual) figure5ColoredTargets

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The four colored batches of Example 5 already yield precisely the true arrows. -/
theorem figure5_colored_stage_one : figure5ColoredH = figure5Arrows := by decide +kernel

/-- Example 6 prints two additional out-neighbors for X2. -/
theorem figure5_x2_out_neighbors :
    ((figure5ColoredH.filter fun pair => pair.1 == 1).map Prod.snd) = [2, 5] := by
  rw [figure5_colored_stage_one]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The extra arrows drawn in Figure 5(c) result from separate singleton interventions. -/
theorem figure5_singleton_stage_one :
    stageOneArrows 12 figure5Arrows (figure5Arrows ++ figure5Virtual)
        ((List.range 12).map fun vertex => [vertex]) =
      figure5Arrows ++ figure5Virtual ++ figure5Cycles.map Prod.swap := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem figure5_strong_components :
    strongComponents 12 figure5ColoredH = [[0, 1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11]] := by
  rw [figure5_colored_stage_one]
  decide +kernel

theorem figure5_lifted_batches : liftedTargets (List.range 12) (strongComponents 12 figure5ColoredH) =
    [[1, 2, 3, 5, 6, 7, 9, 10, 11], [0, 2, 3, 4, 6, 7, 8, 10, 11],
     [0, 1, 3, 4, 5, 7, 8, 9, 11], [0, 1, 2, 4, 5, 6, 8, 9, 10]] := by
  rw [figure5_strong_components]
  decide

/-- Remark 33 permits an observational supergraph. With this broader input,
Remark 34's acyclic shortcut can return an extra descendant arrow. -/
theorem acyclic_supergraph_shortcut :
    stageOneArrows 3 [(0, 1), (1, 2)] [(0, 1), (1, 2), (0, 2)]
        (coloredTargets (List.range 3) (· + 1) 2) = [(0, 1), (1, 2), (0, 2)] := by
  decide

end

end OpenCausalScience.Papers.MokhtarianEtAl2023.CyclicExperimentDesign
