import Lean
import OpenCausalScience.Papers.JaberEtAl2022.Figure4C
import OpenCausalScience.Papers.JaberEtAl2022.Figure5

/-! R-86 Figures 4(b) and 5(a) with the original visibility labels.
The added query on Figure 5(a) exercises the call to marginal IDP. -/

open OpenCausalScience.Papers.JaberEtAl2022
open PagCalculus (MarkedGraph)
open Example3 (Mark)

private def markName : Mark → String
  | .tail => "tail"
  | .arrow => "arrow"
  | .circle => "circle"

private def topology {V : Type} [BEq V] (g : MarkedGraph V) (label : V → String) : Lean.Json :=
  let edges := g.vertices.flatMap fun u =>
    ((g.vertices.dropWhile (· != u)).drop 1).filterMap fun v => do
      let atU ← g.mark u v
      let atV ← g.mark v u
      return (u, atU, v, atV)
  Lean.Json.mkObj [
    ("vertices", Lean.toJson (g.vertices.map label)),
    ("edges", Lean.toJson (edges.map fun (u, a, v, b) =>
      [label u, markName a, label v, markName b])),
    ("visible_directed", Lean.toJson (edges.filterMap fun (u, a, v, b) =>
      if g.visible u v then
        if a == .tail && b == .arrow then some [label u, label v]
        else if a == .arrow && b == .tail then some [label v, label u] else none
      else none))
  ]

private def figure4Label : Figure4C.Vertex → String
  | .w => "W" | .t => "T" | .x => "X" | .z => "Z" | .y => "Y"

private def figure5Label : Figure5.Vertex → String
  | .a => "A" | .b => "B" | .c => "C" | .e => "E" | .f => "F" | .g => "G" | .y => "Y"

private def query (actions outcome evidence : List String) : Lean.Json :=
  Lean.Json.mkObj [("interventions", Lean.toJson actions),
    ("outcomes", Lean.toJson outcome), ("conditioned_on", Lean.toJson evidence)]

private def rat (q : Rat) : Lean.Json :=
  Lean.Json.mkObj [("numerator", Lean.toJson q.num), ("denominator", Lean.toJson q.den)]

#eval do
  let f4 := Figure4C.pag
  let path := [Figure4C.Vertex.x, .w, .y]
  let active := (f4.manipulate [] [.x]).definiteConnectingPath [.z] path
  let exchanges := f4.ruleTwoApplies [] [.x] [.y] [.z]
  unless active && !exchanges do
    throw (IO.userError "Figure 4(b) no longer gives a witness at line 7")
  let f5 := Figure5.pag
  let first := f5.ruleTwoApplies [.f] [.a] [.y] [.b, .e]
  let second := f5.ruleTwoApplies [.f] [.e] [.y] [.a, .b]
  let retained := !(f5.ruleTwoApplies [.e, .f] [.a, .b] [.y] [])
  let singleton := f5.ruleTwoApplies [.e, .f] [.a] [.y] [.b]
  let late := !(f5.ruleTwoApplies [.b] [.c] [.y] [])
  let initialTarget := (f5.induced (Figure5.vertices.filter (· != Figure5.Vertex.b))).possibleAncestors [.y, .c]
  let terminalTarget := Figure5.region initialTarget .c
  let terminalKernel := Figure5.vertices.filter (· != Figure5.Vertex.y)
  let expectedTarget : List Figure5.Vertex := [.c, .e, .f, .g]
  let expectedKernel : List Figure5.Vertex := [.a, .b, .c, .e, .f, .g]
  unless first && second && retained && singleton && late &&
      terminalTarget == expectedTarget && terminalKernel == expectedKernel do
    throw (IO.userError "Figure 5 exchange or marginal IDP replay changed")
  let result := Lean.Json.mkObj [
    ("source", Lean.toJson "R-86 (May 2022), Algorithms 1–2 and Figures 4(b–c), 5(a)"),
    ("graphs", Lean.Json.mkObj [
      ("figure_4b", topology f4 figure4Label), ("figure_5a", topology f5 figure5Label)]),
    ("cases", Lean.Json.arr #[
      Lean.Json.mkObj [
        ("graph", Lean.toJson "figure_4b"), ("query", query ["X"] ["Y"] ["Z"]),
        ("stage", Lean.toJson "action_exchange"),
        ("definite_connecting_path", Lean.toJson (path.map figure4Label)),
        ("blocked_exchange", Lean.toJson ["X"])],
      Lean.Json.mkObj [
        ("graph", Lean.toJson "figure_5a"), ("query", query ["A", "F"] ["Y"] ["B", "E"]),
        ("stage", Lean.toJson "normalization"),
        ("action_to_observation", Lean.toJson ["A"]), ("observation_to_action", Lean.toJson ["E"]),
        ("evidence_bucket_retained", Lean.toJson retained), ("singleton_a_exchangeable", Lean.toJson singleton)],
      Lean.Json.mkObj [
        ("graph", Lean.toJson "figure_5a"), ("query", query ["B"] ["Y"] ["C"]),
        ("stage", Lean.toJson "marginal_idp"), ("reduced_joint_targets", Lean.toJson ["C", "Y"]),
        ("terminal_target_vertices", Lean.toJson (terminalTarget.map figure5Label)),
        ("terminal_kernel_vertices", Lean.toJson (terminalKernel.map figure5Label))]]),
    ("figure_4c_model_pair", Lean.Json.mkObj [
      ("assignment", Lean.Json.mkObj [("X", Lean.toJson 0), ("Z", Lean.toJson 0), ("Y", Lean.toJson 1)]),
      ("reduced_joint", Lean.toJson ([false, true].map fun second =>
        rat (Figure4C.reducedJoint second false false true))),
      ("conditional", Lean.toJson ([false, true].map fun second =>
        rat (Figure4C.conditionalEffect second false false true)))])
  ]
  IO.println result.pretty
