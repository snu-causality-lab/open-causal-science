import Lean
import OpenCausalScience.Papers.GhassamiEtAl2018.SingletonCoverage

open Lean
open OpenCausalScience.Papers.GhassamiEtAl2018.BudgetedOrientation
open OpenCausalScience.Papers.GhassamiEtAl2018.SingletonCoverage

#eval do
  let rows := (List.finRange 8).map fun mask =>
    Json.mkObj [
      ("targets", toJson ((targets mask).map Fin.val)),
      ("per_root_counts", toJson (pathClass.map (directionCount pathClass (targets mask)))),
      ("numerator", toJson (directionCountSum pathClass (targets mask)))
    ]
  IO.println (Json.mkObj [
    ("id", toJson "ghassami-et-al-2018-3-path"),
    ("vertices", toJson ([0, 1, 2] : List Nat)),
    ("edges", toJson ([[0, 1], [1, 2]] : List (List Nat))),
    ("truth_roots", toJson ([0, 1, 2] : List Nat)),
    ("denominator", toJson pathClass.length),
    ("expected", toJson rows)
  ]).compress
