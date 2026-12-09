import Lean
import OpenCausalScience.Papers.MooijClaassen2020.Figure2

/-! Replay the eleven Figure 2 queries and a four-vertex collider regression.
The JSON records whether each query is separated. -/

open OpenCausalScience
open OpenCausalScience.Papers.MooijClaassen2020.Figure2

private def figureLabel (v : Fin 10) : String := s!"X{v.val + 1}"

private def graphJson {n : Nat} (id : String) (label : Fin n → String)
    (graph : MixedGraph n) : Lean.Json :=
  let vertices := List.finRange n
  let edges (leftMark rightMark : Bool) (unique : Bool) :=
    vertices.flatMap fun u => vertices.filterMap fun v =>
      if (!unique || decide (u < v)) && graph.edge u leftMark v rightMark then
        some (label u, label v)
      else none
  Lean.Json.mkObj [
    ("id", Lean.toJson id),
    ("vertices", Lean.toJson (vertices.map label)),
    ("directed", Lean.toJson (edges false true false)),
    ("bidirected", Lean.toJson (edges true true true))
  ]

private structure FigureQuery where
  left : Fin 10
  right : Fin 10
  given : List (Fin 10)
  expectedSeparated : Bool

-- The first ten rows are Figure2.separation_queries; the last is
-- Figure2.conditioning_inside_cycle.
private def figureQueries : List FigureQuery := [
  ⟨7, 8, [], true⟩, ⟨7, 8, [1], false⟩, ⟨7, 8, [6], false⟩,
  ⟨7, 6, [1], true⟩, ⟨7, 6, [3], false⟩, ⟨7, 6, [5], true⟩,
  ⟨9, 6, [], true⟩, ⟨9, 6, [0], false⟩,
  ⟨0, 1, [], true⟩, ⟨0, 1, [2], false⟩,
  ⟨0, 5, [2, 3, 4], false⟩
]

private def verdict (graph criterion : String) (expected : Bool) : Lean.Json :=
  Lean.Json.mkObj [
    ("graph", Lean.toJson graph), ("criterion", Lean.toJson criterion),
    ("expected_separated", Lean.toJson expected)
  ]

private def queryJson (left right : String) (conditioning : List String)
    (verdicts : List Lean.Json) : Lean.Json :=
  Lean.Json.mkObj [
    ("left", Lean.toJson left), ("right", Lean.toJson right),
    ("given", Lean.toJson conditioning), ("verdicts", Lean.toJson verdicts)
  ]

private def figureQueryJson (query : FigureQuery) : IO Lean.Json := do
  let run := fun test graph => separates test graph query.left query.right query.given
  let checks := [
    ("cyclic", "sigma", run MixedGraph.sigmaSeparated cyclic),
    ("canonical", "m", run MixedGraph.mSeparated canonical),
    ("alternative", "m", run MixedGraph.mSeparated alternative)
  ]
  for (graph, criterion, actual) in checks do
    unless actual == query.expectedSeparated do
      let queryName := s!"{figureLabel query.left}, {figureLabel query.right} given {query.given.map figureLabel}"
      throw (IO.userError s!"Figure 2 mismatch ({graph}, {criterion}): {queryName}")
  let expected := checks.map fun (graph, criterion, _) =>
    verdict graph criterion query.expectedSeparated
  let expected ← if query.left == 0 && query.right == 5 && query.given == [2, 3, 4] then do
    unless run MixedGraph.mSeparated cyclic do
      throw (IO.userError "Expected ordinary separation in the cyclic graph when conditioning inside the cycle")
    pure (expected ++ [verdict "cyclic" "m" true])
  else pure expected
  pure <| queryJson (figureLabel query.left) (figureLabel query.right)
    (query.given.map figureLabel) expected

private def sccLabel (v : Fin 4) : String :=
  match v.val with
  | 0 => "X"
  | 1 => "V"
  | 2 => "W"
  | _ => "Y"

-- X ↔ V ↔ Y with V → W and W → V.
private def sccCollider : MixedGraph 4 where
  edge u a v b := if u = v then false else
    let arcs : List (Fin 4 × Fin 4) := [(1, 2), (2, 1)]
    let spouses : List (Fin 4 × Fin 4) := [(0, 1), (1, 3)]
    match a, b with
    | false, false => false
    | false, true => arcs.contains (u, v)
    | true, false => arcs.contains (v, u)
    | true, true => spouses.contains (u, v) || spouses.contains (v, u)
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

private def replay : IO Lean.Json := do
  let queries ← figureQueries.mapM figureQueryJson
  unless sccCollider.sigmaSeparated (· == 0) (· == 3) (fun _ => false) do
    throw (IO.userError "Expected X and Y to be sigma-separated in the SCC collider regression")
  pure <| Lean.Json.mkObj [
    ("graphs", Lean.toJson [
      graphJson "cyclic" figureLabel cyclic,
      graphJson "canonical" figureLabel canonical,
      graphJson "alternative" figureLabel alternative,
      graphJson "scc_collider" sccLabel sccCollider
    ]),
    ("queries", Lean.toJson (queries ++ [
      queryJson "X" "Y" [] [verdict "scc_collider" "sigma" true]
    ]))
  ]

#eval do IO.println (← replay).compress
