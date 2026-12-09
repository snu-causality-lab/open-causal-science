import Lean
import OpenCausalScience.Papers.VanDerZanderEtAl2015.Examples

open OpenCausalScience
open OpenCausalScience.Papers.KimEtAl2026.BayesBallCorrectness (hasDirectedWalk)
open OpenCausalScience.Papers.VanDerZanderEtAl2015.Examples
open OpenCausalScience.Papers.VanDerZanderLiskiewicz2020.FindMinSepInDAG
  (ancestralBool reachable)

/- The one-sided search of FindNearestSep, using the verified 2020 reachability
   primitive. The 2015 companion states the nearest-separator specification. -/
private def nearest {n : Nat} (G : DAG n) (left right : Fin n)
    (allowed : Fin n → Bool) : Option (List (Fin n)) :=
  let ancestors := ancestralBool G (· == left) (· == right) (fun _ => false)
  let candidates := fun v => allowed v && ancestors v && v != left && v != right
  let fromLeft := reachable G ancestors (· == left) candidates
  if fromLeft right then none
  else some ((List.finRange n).filter fun v => candidates v && fromLeft v)

private def names {n : Nat} (labels : Fin n → String) (vertices : List (Fin n)) : Lean.Json :=
  Lean.toJson (vertices.map labels)

private def directedEdges {n : Nat} (G : DAG n) (labels : Fin n → String) : Lean.Json :=
  Lean.toJson <| (List.finRange n).flatMap fun a =>
    ((List.finRange n).filter (G.edge a)).map fun b => [labels a, labels b]

private def figure1Label (v : Fin 5) : String :=
  match v.val with
  | 0 => "W"
  | 1 => "Z"
  | 2 => "U"
  | 3 => "X"
  | _ => "Y"

private def figure1Replay : IO Lean.Json := do
  let G := Figure1.graph
  let Gc := G.deleteArrow Figure1.x Figure1.y
  let measured := fun v => v != Figure1.u
  let allowed := fun v => measured v && v != Figure1.y && !hasDirectedWalk G Figure1.y v
  let result := nearest Gc Figure1.y Figure1.z allowed
  let expected := [Figure1.w]
  unless result == some expected do
    throw (IO.userError "Figure 1(B): expected the outcome-side nearest separator {W}")
  let outcomeSeparated := Gc.dSeparated Figure1.y Figure1.z expected
  let treatmentSeparated := Gc.dSeparated Figure1.x Figure1.z expected
  let outcomeSeparatedWithoutCovariates := Gc.dSeparated Figure1.y Figure1.z []
  unless outcomeSeparated == some true && treatmentSeparated == some false &&
      outcomeSeparatedWithoutCovariates == some false do
    throw (IO.userError "Figure 1(B): unexpected d-separation result")
  return Lean.Json.mkObj [
    ("id", Lean.toJson "figure-1b"),
    ("vertices", names figure1Label (List.finRange 5)),
    ("directed_edges", directedEdges G figure1Label),
    ("measured", names figure1Label ((List.finRange 5).filter measured)),
    ("allowed_covariates", names figure1Label ((List.finRange 5).filter fun v =>
      allowed v && v != Figure1.z)),
    ("treatment", Lean.toJson "X"),
    ("outcome", Lean.toJson "Y"),
    ("instrument", Lean.toJson "Z"),
    ("expected_covariates", names figure1Label expected),
    ("expected_outcome_separated", Lean.toJson (outcomeSeparated == some true)),
    ("expected_treatment_connected", Lean.toJson (treatmentSeparated == some false)),
    ("expected_outcome_separated_without_covariates",
      Lean.toJson (outcomeSeparatedWithoutCovariates == some true))
  ]

-- The directed graph of 2015 Figure 2, before moralization. U₁ and U₂ are latent.
private def figure2Arrows : List (Fin 8 × Fin 8) :=
  [(0, 1), (1, 2), (2, 5), (2, 3), (3, 4), (4, 5), (4, 6), (6, 7), (0, 7)]

private def figure2Graph : DAG 8 where
  edge a b := figure2Arrows.contains (a, b)
  rank v := v.val
  edge_increases := by decide

private def figure2Label (v : Fin 8) : String :=
  match v.val with
  | 0 => "U2"
  | 1 => "D"
  | 2 => "A"
  | 3 => "C"
  | 4 => "B"
  | 5 => "Z"
  | 6 => "U1"
  | _ => "Y"

private def figure2Replay : IO Lean.Json := do
  let measured : Fin 8 → Bool := fun v => v != 0 && v != 6
  let left : Fin 8 := 7
  let right : Fin 8 := 5
  let allowed := fun v => measured v && v != left && v != right
  let fromOutcome := nearest figure2Graph left right allowed
  let fromInstrument := nearest figure2Graph right left allowed
  let expectedOutcome : List (Fin 8) := [1, 4]
  let expectedInstrument : List (Fin 8) := [2, 4]
  unless fromOutcome == some expectedOutcome && fromInstrument == some expectedInstrument do
    throw (IO.userError "Figure 2: the two directions must return {B,D} and {A,B}")
  return Lean.Json.mkObj [
    ("id", Lean.toJson "figure-2"),
    ("vertices", names figure2Label (List.finRange 8)),
    ("directed_edges", directedEdges figure2Graph figure2Label),
    ("measured", names figure2Label ((List.finRange 8).filter measured)),
    ("allowed_covariates", names figure2Label ((List.finRange 8).filter allowed)),
    ("outcome", Lean.toJson (figure2Label left)),
    ("instrument", Lean.toJson (figure2Label right)),
    ("expected_outcome_side", names figure2Label expectedOutcome),
    ("expected_instrument_side", names figure2Label expectedInstrument)
  ]

#eval do
  let figure1 ← figure1Replay
  let figure2 ← figure2Replay
  IO.println (Lean.Json.mkObj [("ancestral_instrument", figure1),
    ("nearest_separator", figure2)]).compress
