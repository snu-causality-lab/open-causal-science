module
public import OpenCausalScience.Papers.HauserBuhlmann2014.OptSingle

/-! OptSingle on the nine-vertex tree in Hauser and Bühlmann (2014),
Figure 3, p. 931. Labels in the source run from 1 to 9.
<https://people.math.ethz.ch/~peterbu/Files/Manuscripts/active-learning.pdf#page=6>
-/

namespace OpenCausalScience.Papers.HauserBuhlmann2014.Figure3

open OpenCausalScience
open OptSingle
open OpenCausalScience.Papers.VermaPearl1990.DAGEquivalence (signaturesMatch)

@[expose] public section

abbrev Vertex := Fin 9

/-- The eight undirected edges in Figure 3(a), stored in one orientation each. -/
def skeleton : List (Vertex × Vertex) :=
  [(0, 1), (1, 2), (2, 3), (2, 4), (4, 5), (4, 6), (4, 7), (4, 8)]

def distanceRows : List (List Nat) :=
  [[0, 1, 2, 3, 3, 4, 4, 4, 4],
   [1, 0, 1, 2, 2, 3, 3, 3, 3],
   [2, 1, 0, 1, 1, 2, 2, 2, 2],
   [3, 2, 1, 0, 2, 3, 3, 3, 3],
   [3, 2, 1, 2, 0, 1, 1, 1, 1],
   [4, 3, 2, 3, 1, 0, 2, 2, 2],
   [4, 3, 2, 3, 1, 2, 0, 2, 2],
   [4, 3, 2, 3, 1, 2, 2, 0, 2],
   [4, 3, 2, 3, 1, 2, 2, 2, 0]]

def outward (root : Vertex) : DAG 9 where
  rank v := distanceRows[root.val]![v.val]!
  edge u v :=
    (skeleton.contains (u, v) || skeleton.contains (v, u)) &&
      decide (distanceRows[root.val]![u.val]! < distanceRows[root.val]![v.val]!)
  edge_increases _ _ h := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

def roots : List Vertex := List.finRange 9

def truth : Vertex := 2

theorem roots_observational_match (root : Vertex) :
    signaturesMatch (outward truth) (outward root) = true := by
  revert root
  decide +kernel

def incoming (root target : Vertex) : List Vertex := roots.filter fun u => (outward root).edge u target

/-- In the current class, retain exactly the roots with the same singleton
outcome as the supplied true root. -/
def after (classRoots : List Vertex) (target trueRoot : Vertex) : List Vertex :=
  classRoots.filter fun candidate => incoming candidate target == incoming trueRoot target

def remainingLines (classRoots : List Vertex) : List (Vertex × Vertex) :=
  skeleton.filter fun (u, v) =>
    classRoots.any (fun r => (outward r).edge u v) &&
    classRoots.any (fun r => (outward r).edge v u)

def worstRemaining (classRoots : List Vertex) (target : Vertex) : Nat :=
  worst (fun possible => (remainingLines (after classRoots target possible)).length) classRoots

def scores (classRoots : List Vertex) : List Nat := roots.map (worstRemaining classRoots)

def select (values : List (Vertex × Nat)) : Option Vertex :=
  (values.foldl (fun best candidate =>
    match best with
    | none => some candidate
    | some current => if candidate.2 < current.2 then some candidate else some current) none).map Prod.fst

/-- Search targets in numerical order and keep the first minimizer. -/
def next (classRoots : List Vertex) : Option Vertex :=
  if (remainingLines classRoots).isEmpty then none else select (roots.zip (scores classRoots))

def stages : List (List Vertex) :=
  let afterFive := after roots 4 truth
  let afterTwo := after afterFive 1 truth
  [roots, afterFive, afterTwo, after afterTwo 2 truth]

def expectedRows : List (List Nat) :=
  [[7, 6, 4, 7, 3, 7, 7, 7, 7],
   [2, 1, 1, 2, 3, 3, 3, 3, 3],
   [1, 1, 0, 0, 1, 1, 1, 1, 1]]

theorem figure3_scores : (stages.take 3).map scores = expectedRows := by decide +kernel

/-- The second printed row counts one more than the number of remaining lines for each target. -/
theorem figure3_second_printed_row :
    ((scores (after roots 4 truth)).map (· + 1)) = [3, 2, 2, 3, 4, 4, 4, 4, 4] := by
  decide +kernel

theorem figure3_targets : stages.map next = [some 4, some 1, some 2, none] := by decide +kernel

theorem figure3_remaining_counts : stages.map (fun current => (remainingLines current).length) =
    [8, 3, 1, 0] := by decide +kernel

end
end OpenCausalScience.Papers.HauserBuhlmann2014.Figure3
