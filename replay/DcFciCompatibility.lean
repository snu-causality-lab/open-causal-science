import Lean.Data.Json
import OpenCausalScience.Papers.RibeiroHeider2026.CompatibilityScore

/-! The candidate scores in Example 1 using the displayed posteriors. -/

open Lean (Json toJson)
open OpenCausalScience.Papers.RibeiroHeider2026.CompatibilityScore

private def fraction (p : Rat) : String :=
  s!"{p.num}/{p.den}"

private def fixture (probabilities : List Rat) (predictions : List Bool) : Json :=
  let probs := List.zipWith hypothesisProbability predictions probabilities
  let (lower, agreement, upper) := comparisonScore probs
  Json.mkObj [
    ("independent", toJson predictions),
    ("hypothesis_probabilities", toJson (probs.map fraction)),
    ("frechet_lower", toJson (fraction lower)),
    ("one_minus_mse", toJson (fraction agreement)),
    ("frechet_upper", toJson (fraction upper))
  ]

private def roundReports (probabilities : List Rat) (candidates : List (String × List Bool)) :
    Json :=
  let upper (predictions : List Bool) :=
    (frechetBounds (List.zipWith hypothesisProbability predictions probabilities)).2
  let ranked := candidates.mergeSort (fun a b => decide (upper b.2 ≤ upper a.2))
  Json.mkObj [
    ("prob_independent", toJson (probabilities.map fraction)),
    ("candidates", Json.mkObj (candidates.map fun (name, predictions) =>
      (name, fixture probabilities predictions))),
    ("rank_by_upper", toJson (ranked.map Prod.fst))
  ]

private def figureOne : Json :=
  let (lower, upper) := figureOneScore
  Json.mkObj [
    ("variables", toJson ["A", "B", "X", "Y"]),
    ("directed", toJson ([[2, 0], [0, 3], [1, 3]] : List (List Nat))),
    ("bidirected", toJson ([[0, 1]] : List (List Nat))),
    ("tests", .arr ((figureOneTests.map fun test => Json.mkObj [
      ("left", toJson test.left.val),
      ("right", toJson test.right.val),
      ("given", toJson (test.given.map Fin.val)),
      ("prob_independent", toJson (fraction test.probIndependent)),
      ("separated", toJson (figureOneIndependent test))
    ]).toArray)),
    ("frechet_lower", toJson (fraction lower)),
    ("frechet_upper", toJson (fraction upper))
  ]

#eval IO.println (Json.mkObj [
  ("figure_one", figureOne),
  ("order_zero", roundReports [671 / 1000] [("a", [false]), ("b", [true])]),
  ("order_one", roundReports [388 / 1000, 198 / 1000] [
    ("c", [false, false]), ("d", [true, false]), ("e", [false, true])]),
  ("order_two", roundReports [683 / 1000] [("g", [false]), ("h", [true])]),
  ("no_disagreement", fixture [] [])
]).compress
