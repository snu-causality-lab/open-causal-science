import Lean.Data.Json
import OpenCausalScience.Papers.CorreaBareinboim2020StochasticInterventions.RuleTwo
import OpenCausalScience.Papers.MaitiEtAl2025.MonotonicityReduction

open Lean (Json toJson)
open OpenCausalScience (MixedGraph)
open OpenCausalScience.Papers.CorreaBareinboim2020StochasticInterventions.RuleTwo
open OpenCausalScience.Papers.MaitiEtAl2025.MonotonicityReduction

private def labels (v : Fin 7) : String :=
  #["R", "W", "X", "Z", "Y", "sx", "sz"][v.val]'v.isLt

private def diagram (G : Diagram 7) : Json :=
  let edges (arcs : List (Fin 7 × Fin 7)) := arcs.map fun (u, v) => [labels u, labels v]
  Json.mkObj [
    ("nodes", toJson ((List.finRange 7).map labels)),
    ("directed", toJson (edges G.directed)),
    ("bidirected", toJson (edges G.bidirected))
  ]

private def graphCase (name : String) (before after : Diagram 7) (cond : List (Fin 7)) : Json :=
  let (first, second) := ruleTwoChecks before after
    (MixedGraph.vertices [4]) (MixedGraph.vertices [3]) (MixedGraph.vertices cond)
  Json.mkObj [
    ("name", toJson name),
    ("before", diagram before),
    ("after", diagram after),
    ("outcome", toJson "Y"),
    ("changed", toJson "Z"),
    ("given", toJson (cond.map labels)),
    ("checks", toJson [first, second])
  ]

private def term (t : Term) : Json :=
  let assignment := match t.assignment with
    | .lower => "lower"
    | .upper => "upper"
  Json.mkObj [
    ("coefficient", toJson (if t.subtract then (-1 : Int) else 1)),
    ("assignment", toJson assignment),
    ("response", toJson t.response)
  ]

private def reductionCases : List Json :=
  let bits := [false, true]
  bits.flatMap fun lower => bits.flatMap fun upper => bits.map fun difference =>
    Json.mkObj [
      ("lower_value", toJson lower),
      ("upper_value", toJson upper),
      ("difference_value", toJson difference),
      ("terms", toJson ((reduce lower upper difference).map term))
    ]

#eval IO.println <| (Json.mkObj [
  ("stochastic_rule_two", toJson [
    graphCase "figure-3-equation-16" figureThreeTarget figureThreeTargetWithAtomic [0],
    graphCase "figure-3-surrogate-experiment" figureThreeAtomic figureThreeSurrogate [0, 2],
    graphCase "figure-3-surrogate-without-x" figureThreeAtomic figureThreeSurrogate [0]
  ]),
  ("binary_monotonicity_reduction", toJson reductionCases)
]).compress
