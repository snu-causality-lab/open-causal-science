import Lean
import OpenCausalScience.Papers.RibeiroEtAl2024.AnchorFCI

open Lean OpenCausalScience.Papers.RibeiroEtAl2024.AnchorFCI
open Figure1

private def label (v : Fin 8) : String :=
  (["G1", "G2", "G3", "A", "B", "C", "D", "E"] : List String).get v

private def labels (es : List (Fin 8 × Fin 8)) : List (List String) :=
  es.map fun (x, y) => [label x, label y]

private def markName (arrow : Bool) : String := if arrow then "arrow" else "circle"

private def voteName : TripleVote → String
  | .collider => "collider"
  | .noncollider => "noncollider"
  | .ambiguous => "ambiguous"

private def voteSummary (inside outside : Nat) (result : TripleVote) : Json :=
  Json.mkObj [("inside", toJson inside), ("outside", toJson outside),
    ("classification", toJson (voteName result))]

#eval do
  let votes := triples.map fun (x, m, y) =>
    let (inside, outside, result) := tripleVote mag x m y
    Json.mkObj [("triple", toJson [label x, label m, label y]),
      ("distinct", voteSummary inside outside result)]
  let (inside, outside) := voteCounts repeatedSeparatorVotes 0
  let (distinctInside, distinctOutside) := voteCounts repeatedSeparatorVotes.eraseDups 0
  let endpoints := crossPairs.map fun (a, t) =>
    [label a, markName (prescribedArrowhead anchors.contains a t),
      label t, markName (prescribedArrowhead anchors.contains t a)]
  let examples := Json.mkObj [
    ("no_votes", Json.mkObj [("distinct", toJson (voteName (majority 0 0))),
      ("pcalg", toJson (voteName (pcalgMajority 0 0)))]),
    ("repeated_separator", Json.mkObj [
      ("center", toJson (0 : Nat)),
      ("ordered_accepted_sets", toJson (repeatedSeparatorVotes.map (List.map Fin.val))),
      ("distinct", voteSummary distinctInside distinctOutside (majority distinctInside distinctOutside)),
      ("pcalg", voteSummary inside outside (pcalgMajority inside outside))])]
  IO.println (Json.mkObj [
    ("id", toJson "ribeiro-et-al-2024-anchor-fci"),
    ("figure_1a", Json.mkObj [
      ("anchors", toJson (anchors.map label)),
      ("targets", toJson (targets.map label)),
      ("directed", toJson (labels arrows)),
      ("bidirected", toJson (labels bidirected)),
      ("expected", Json.mkObj [("prescribed_marks", toJson endpoints), ("votes", toJson votes)])]),
    ("majority_examples", examples)]).compress
