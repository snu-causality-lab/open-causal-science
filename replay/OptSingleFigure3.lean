import Lean
import OpenCausalScience.Papers.HauserBuhlmann2014.Figure3

open Lean
open OpenCausalScience.Papers.HauserBuhlmann2014.Figure3

private def label (v : Vertex) : Nat := v.val + 1

private def pairs (vertices : List (Vertex × Vertex)) : Json :=
  toJson (vertices.map fun (u, v) => [label u, label v])

#eval do
  let selected := stages.map fun current => (next current).map label
  let stageJson := Json.mkObj [
    ("compatible_roots", toJson (stages.map (List.map label))),
    ("unresolved_edges", toJson (stages.map (pairs ∘ remainingLines))),
    ("candidate_scores", toJson ((stages.take 3).map scores)),
    ("printed_middle_row", toJson ([3, 2, 2, 3, 4, 4, 4, 4, 4] : List Nat)),
    ("selected_targets", toJson selected)
  ]
  IO.println (Json.mkObj [
    ("id", toJson "hauser-buhlmann-2014-figure-3"),
    ("vertices", toJson (roots.map label)),
    ("edges", pairs skeleton),
    ("true_root", toJson (label truth)),
    ("expected", stageJson)
  ]).compress
