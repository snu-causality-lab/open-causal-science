import Lean
import OpenCausalScience.Papers.ChooShiragur2023RAdaptivity.SingleCliqueRound

/-! The current-round choice for a triangle, under the one-clique case
of UAI 2023 Algorithm 2. The cases pass a current state independently. -/

open Lean
open OpenCausalScience.Papers.ChooShiragur2023RAdaptivity.SingleCliqueRound
open OpenCausalScience.Papers.HauserBuhlmann2012.InterventionalEquivalence (Target)

private def label (v : Fin 3) : String := (#["A", "B", "C"] : Array String)[v.val]?.getD "?"

private def roundCase (id : String) (rounds roundIndex : Nat) (component : Option (Target 3)) :
    Json :=
  Json.mkObj [
    ("id", toJson id),
    ("rounds", toJson rounds),
    ("round_index", toJson roundIndex),
    ("has_unresolved_clique", toJson component.isSome),
    ("targets", toJson ((chooseSingleCliqueRound rounds roundIndex component).map (·.map label)))
  ]

#eval IO.println (Json.mkObj [
  ("vertices", toJson ((List.finRange 3).map label)),
  ("clique_edges", toJson ([["A", "B"], ["A", "C"], ["B", "C"]] : List (List String))),
  ("target_semantics", toJson ("separate_singletons" : String)),
  ("cases", toJson [
    roundCase "ordinary_round" 2 0 (some (fun _ => true)),
    roundCase "final_round_with_unresolved_clique" 2 1 (some (fun _ => true)),
    roundCase "final_round_with_no_lines" 2 1 none,
    roundCase "invalid_round_index" 1 1 none
  ])
]).compress
