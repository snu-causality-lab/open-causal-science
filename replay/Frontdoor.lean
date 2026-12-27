import Lean
import OpenCausalScience.Papers.WienobstEtAl2024.FrontdoorSearch

open OpenCausalScience OpenCausalScience.Papers.WienobstEtAl2024.FrontdoorSearch

private def edgeIndex (u v : Fin 4) : Nat :=
  match u.val, v.val with
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 2
  | 1, 2 => 3
  | 1, 3 => 4
  | 2, 3 => 5
  | _, _ => 6

private def orderedDAG (n : Nat) (hasEdge : Fin n → Fin n → Bool) : DAG n where
  edge u v := decide (u.val < v.val) && hasEdge u v
  rank := Fin.val
  edge_increases _ _ present := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at present
    exact present.1

private def graphVerdicts (edges : Fin 64) : List (Nat × Option (List Nat)) :=
  let graph := orderedDAG 4 fun u v => edges.val.testBit (edgeIndex u v)
  (List.finRange 625).filterMap fun query =>
    let role := fun (v : Fin 4) => query.val / 5 ^ v.val % 5
    let x := fun v => role v == 1
    let y := fun v => role v == 2
    let required := fun v => role v == 3
    let allowed := fun v => required v || role v == 4
    if (List.finRange 4).any x && (List.finRange 4).any y then
      some (query.val, (findFrontdoorSet graph x y required allowed).map fun z =>
        ((List.finRange 4).filter z).map Fin.val)
    else none

-- Enumerate ordered four-vertex DAGs and all legal nonempty endpoint queries.
#eval IO.println ((Lean.toJson ((List.finRange 64).map fun edges =>
  (edges.val, graphVerdicts edges))).compress)
