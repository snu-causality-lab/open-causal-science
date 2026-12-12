import Lean.Data.Json
import OpenCausalScience.Papers.BelloHonorio2018.PathQueries
import OpenCausalScience.Papers.HyttinenEtAl2012.DirectEffects

open Lean
open OpenCausalScience.Papers.BelloHonorio2018.PathQueries
open OpenCausalScience.Papers.HyttinenEtAl2012.DirectEffects

private def label (v : Fin 3) : String := (#[ "A", "B", "C" ] : Array String)[v.val]?.getD "?"

private def edges (query : Query) : List (List String) :=
  (List.finRange 3).flatMap fun u =>
    ((List.finRange 3).filter (query u)).map fun v => [label u, label v]

private def pathCase (shortcut : Bool) : Json :=
  let query := orderedQuery true shortcut true
  Json.mkObj [
    ("positive_answers", toJson (edges query)),
    ("reduced_edges", toJson (edges (reduce query)))
  ]

private def experiment (target : String) (effects : List (String × Rat)) : Json :=
  Json.mkObj [
    ("targets", toJson [target]),
    ("effects", toJson (effects.map fun (outcome, effect) => [target, outcome, toString effect]))
  ]

#eval IO.println (Json.mkObj [
  ("vertices", toJson ((List.finRange 3).map label)),
  ("path_queries", toJson [pathCase false, pathCase true]),
  ("llc", Json.mkObj [
    ("experiments", toJson [
      experiment "A" [("B", observed.ab), ("C", observed.ac)],
      experiment "B" [("A", observed.ba), ("C", observed.bc)],
      experiment "C" [("A", observed.ca), ("B", observed.cb)]
    ]),
    ("coefficients", toJson [
      ["B", "A", toString solution.ba], ["C", "A", toString solution.ca],
      ["A", "B", toString solution.ab], ["C", "B", toString solution.cb],
      ["A", "C", toString solution.ac], ["B", "C", toString solution.bc]
    ])
  ])
]).compress
