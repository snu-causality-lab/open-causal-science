module

public import Std

@[expose] public section

/-!
# Perfect singleton interventions in He and Geng (2008)

The computations use the published JMLR Figure 3 skeleton, Figure 4 DAG labels,
and the tree component in Figures 1 and 2. Section 4.3 compares the largest
remaining block and the entropy of the outcome sizes under a uniform DAG prior.
-/

namespace OpenCausalScience.Papers.HeGeng2008.SingletonPartitions

abbrev Arrow := Nat × Nat

structure Outcome where
  parents : List Nat
  dagIds : List Nat
  deriving DecidableEq, Repr

def orient (skeleton : List Arrow) (mask : Nat) : List Arrow :=
  skeleton.zipIdx |>.map fun (edge, i) =>
    if mask.testBit i then edge else (edge.2, edge.1)

def acyclic (arrows : List Arrow) : Nat → List Nat → Bool
  | 0, remaining => remaining.isEmpty
  | fuel + 1, remaining =>
      match remaining.find? (fun v =>
        !(arrows.any fun (u, w) => w == v && remaining.contains u)) with
      | none => remaining.isEmpty
      | some v => acyclic arrows fuel (remaining.erase v)

def noUnshieldedCollider (skeleton arrows : List Arrow) : Bool :=
  arrows.all fun (u, v) => arrows.all fun (w, x) =>
    u == w || v != x || skeleton.contains (u, w) || skeleton.contains (w, u)

def dagMasks (vertices : List Nat) (skeleton : List Arrow) : List Nat :=
  (List.range (2 ^ skeleton.length)).filter fun mask =>
    let arrows := orient skeleton mask
    acyclic arrows vertices.length vertices && noUnshieldedCollider skeleton arrows

def cutSkeleton (target : Nat) (arrows : List Arrow) : List Arrow :=
  (arrows.filter fun (_, v) => v != target).map fun (u, v) => (min u v, max u v)

def parents (vertices : List Nat) (target : Nat) (arrows : List Arrow) : List Nat :=
  vertices.filter fun v => arrows.contains (v, target)

def insertOrdered {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: rest => if le x y then x :: y :: rest else y :: insertOrdered le x rest

def lexLE : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => decide (x < y) || (x == y && lexLE xs ys)

def outcomes (vertices : List Nat) (arrows : List (Nat × List Arrow))
    (target : Nat) : List Outcome :=
  let byParents := arrows.map fun (id, edges) => (parents vertices target edges, id)
  let keys := (byParents.map Prod.fst).foldl (fun keys key =>
    if keys.contains key then keys else insertOrdered lexLE key keys) []
  keys.map fun key => ⟨key, (byParents.filter fun row => row.1 == key).map Prod.snd⟩

def keysMatchCuts (vertices : List Nat) (arrows : List (Nat × List Arrow)) : Bool :=
  vertices.all fun v => arrows.all fun (_, first) => arrows.all fun (_, second) =>
    (parents vertices v first == parents vertices v second) ==
      (cutSkeleton v first == cutSkeleton v second)

def figure3Vertices : List Nat := [1, 2, 3, 4, 5]

def figure3Skeleton : List Arrow := [(1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (4, 5)]

-- The forward arc in position i contributes 2^i to the mask.
def figure4Masks : List Nat := [59, 63, 62, 60, 44, 57, 56, 48, 32, 36, 0, 4]

def figure4Dags : List (Nat × List Arrow) :=
  figure4Masks.zipIdx |>.map fun (mask, i) => (i + 1, orient figure3Skeleton mask)

theorem figure4_is_exact_enumeration :
    dagMasks figure3Vertices figure3Skeleton = figure4Masks.foldl (fun xs x => insertOrdered (fun a b => decide (a ≤ b)) x xs) [] := by decide

theorem figure3_keys_match_cut_skeletons : keysMatchCuts figure3Vertices figure4Dags = true :=
  by decide

def figure3Outcomes (target : Nat) : List Outcome :=
  outcomes figure3Vertices figure4Dags target

theorem figure3_outcomes :
    figure3Vertices.map figure3Outcomes =
      [[⟨[], [1, 2]⟩, ⟨[2], [3]⟩, ⟨[2, 3], [4, 5, 7, 8, 9, 10, 11, 12]⟩, ⟨[3], [6]⟩],
       [⟨[], [3, 4, 5]⟩, ⟨[1], [2]⟩, ⟨[1, 3], [1, 6]⟩, ⟨[3], [7]⟩, ⟨[3, 4], [8, 9, 11]⟩,
        ⟨[4], [10, 12]⟩],
       [⟨[], [6, 7, 8]⟩, ⟨[1], [1]⟩, ⟨[1, 2], [2, 3]⟩, ⟨[2], [4]⟩, ⟨[2, 4], [5, 10, 12]⟩,
        ⟨[4], [9, 11]⟩],
       [⟨[], [9, 10]⟩, ⟨[2], [5]⟩, ⟨[2, 3], [1, 2, 3, 4, 6, 7]⟩, ⟨[3], [8]⟩,
        ⟨[5], [11, 12]⟩],
       [⟨[], [11, 12]⟩, ⟨[4], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩]] := by decide

def treeVertices : List Nat := [1, 2, 3, 4]

def treeSkeleton : List Arrow := [(1, 2), (1, 3), (2, 4)]

def figure1FixedArrows : List Arrow := [(2, 5), (3, 5)]

-- Indices 0, 1, 2 and 3 name the paper's G, G₁, G₂ and G₃.
def figure2Masks : List Nat := [7, 6, 2, 5]

def figure2Dags : List (Nat × List Arrow) :=
  figure2Masks.zipIdx |>.map fun (mask, i) =>
    (i, orient treeSkeleton mask ++ figure1FixedArrows)

theorem figure2_tree_is_exact_enumeration :
    dagMasks treeVertices treeSkeleton = figure2Masks.foldl (fun xs x => insertOrdered (fun a b => decide (a ≤ b)) x xs) [] := by decide

theorem tree_keys_match_cut_skeletons : keysMatchCuts treeVertices figure2Dags = true :=
  by decide

def treeOutcomes (target : Nat) : List Outcome :=
  outcomes treeVertices figure2Dags target

theorem table7_outcomes :
    treeVertices.map treeOutcomes =
      [[⟨[], [0]⟩, ⟨[2], [1, 2]⟩, ⟨[3], [3]⟩],
       [⟨[], [1]⟩, ⟨[1], [0, 3]⟩, ⟨[4], [2]⟩],
       [⟨[], [3]⟩, ⟨[1], [0, 1, 2]⟩],
       [⟨[], [2]⟩, ⟨[2], [0, 1, 3]⟩]] := by decide

def outcomeSizes (blocks : List Outcome) : List Nat :=
  blocks.map fun row => row.dagIds.length

def largestBlock (blocks : List Outcome) : Nat := (outcomeSizes blocks).foldl max 0

/-- For fixed total L, the natural-log entropy is log L minus
L⁻¹ log of the product of the positive sizes raised to those sizes. -/
def entropyProduct (blocks : List Outcome) : Nat :=
  (outcomeSizes blocks).foldl (fun product size => product * size ^ size) 1

theorem figure3_objectives :
    figure3Vertices.map (largestBlock ∘ figure3Outcomes) = [8, 3, 3, 6, 10] ∧
    figure3Vertices.map (fun v => (outcomeSizes (figure3Outcomes v)).sum) = [12, 12, 12, 12, 12] ∧
    figure3Vertices.map (entropyProduct ∘ figure3Outcomes) =
      [67108864, 11664, 11664, 746496, 40000000000] := by decide

theorem table7_objectives :
    treeVertices.map (largestBlock ∘ treeOutcomes) = [2, 2, 3, 3] ∧
    treeVertices.map (fun v => (outcomeSizes (treeOutcomes v)).sum) = [4, 4, 4, 4] ∧
    treeVertices.map (entropyProduct ∘ treeOutcomes) = [4, 4, 27, 27] := by decide

theorem table7_target_root_singletons :
    treeVertices.map (fun v => (treeOutcomes v).filter fun block => block.parents.isEmpty) =
      [[⟨[], [0]⟩], [⟨[], [1]⟩], [⟨[], [3]⟩], [⟨[], [2]⟩]] := by decide

end OpenCausalScience.Papers.HeGeng2008.SingletonPartitions
