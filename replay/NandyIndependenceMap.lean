import Lean
import OpenCausalScience.Examples.DSeparation
import OpenCausalScience.Papers.NandyEtAl2018.IndependenceMapCharacterization

open Lean OpenCausalScience
open OpenCausalScience.Examples
open OpenCausalScience.Papers.NandyEtAl2018.IndependenceMapCharacterization

private abbrev CIQuery := Fin 4 × Fin 4 × List (Fin 4)

/-- For these four-vertex fixtures, scan the complete list of singleton CI
queries for one that belongs to `CI(H)` and fails in `CI(G)`. -/
private def violatedCI (g h : DAG 4) : Option CIQuery :=
  singletonQueries.find? fun (source, target, conditioned) =>
    h.dSeparated source target conditioned == some true &&
    g.dSeparated source target conditioned == some false

private def graphJson (graph : DAG 4) (label : Fin 4 → String) : Json :=
  let vertices := List.finRange 4
  let edges := vertices.flatMap fun source =>
    (vertices.filter (graph.edge source)).map fun target => (label source, label target)
  Json.mkObj [("vertices", toJson (vertices.map label)), ("edges", toJson edges)]

private def witnessJson (label : Fin 4 → String) (query : CIQuery) : Json :=
  let (source, target, conditioned) := query
  Json.mkObj [
    ("source", toJson (label source)),
    ("target", toJson (label target)),
    ("conditioned", toJson (conditioned.map label))
  ]

private def checkCase (id : String) (g h : DAG 4) (label : Fin 4 → String)
    (expected : Option CIQuery) : IO Json := do
  let witness := violatedCI g h
  unless witness == expected do
    throw (IO.userError s!"{id}: unexpected violated CI")
  return Json.mkObj [
    ("id", toJson id),
    ("g", graphJson g label),
    ("h", graphJson h label),
    ("expected", Json.mkObj [
      ("is_independence_map", toJson witness.isNone),
      ("witness", (witness.map (witnessJson label)).getD Json.null)
    ])
  ]

#eval do
  let examplesLabel (v : Fin 4) := ["X", "Y", "M", "D"].get v
  let numberedLabel (v : Fin 4) := s!"X{v.val + 1}"
  let chainCollider ← checkCase "chain_collider" chain collider examplesLabel (some (x, y, []))
  let colliderChain ← checkCase "collider_chain" collider chain examplesLabel (some (x, y, [m]))
  let self ← checkCase "descendant_endpoint_self" descendantEndpoint descendantEndpoint numberedLabel none
  IO.println ((Json.mkObj [("cases", toJson [chainCollider, colliderChain, self])]).compress)
