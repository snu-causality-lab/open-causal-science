import Lean.Data.Json
import OpenCausalScience.Papers.Tian2008.Figure3
import OpenCausalScience.Papers.PearlBareinboim2014.Figure4A

/-! Exact finite fixtures from the Tian and Pearl–Bareinboim paper modules. -/

open OpenCausalScience
open Lean (Json toJson)

private def graphJson {n : Nat} (label : Fin n → String) (G : MixedGraph n) : Json :=
  let vertices := List.finRange n
  let edges (present : Fin n → Fin n → Bool) := vertices.flatMap fun u =>
    (vertices.filter (present u)).map fun v => [label u, label v]
  Json.mkObj [
    ("vertices", toJson (vertices.map label)),
    ("directed", toJson (edges fun u v => G.edge u false v true)),
    ("bidirected", toJson (edges fun u v => decide (u < v) && G.edge u true v true))
  ]

private def rational (r : Rat) : String := s!"{r.num}/{r.den}"

namespace TianReplay

open OpenCausalScience.Papers.Tian2008.Figure3

private def label (v : Fin 7) : String :=
  #["Z1", "X1", "Z2", "X2", "Z3", "X3", "Y"][v.val]'v.isLt

private def cellKey (c : Cell) : String :=
  String.ofList ([c.z1, c.x1, c.z2, c.x2, c.z3, c.x3, c.y].map fun b => if b then '1' else '0')

def fixture : IO Json := do
  let value := equation41Value false
  let alternatives := [policyValue false false, policyValue false true,
    policyValue true false, policyValue true true]
  let atomic := [atomicJointCell false, atomicJointCell true]
  unless value == 9/20 && equation41Value true == value &&
      alternatives.all (· == value) && atomic == [3/80, 1/16] do
    throw (IO.userError "Unexpected Tian Figure 3 query values")
  unless cells.length == 128 && cells.all
      (fun c => decide (0 < observedCell false c) && observedCell false c == observedCell true c) do
    throw (IO.userError "Unexpected Tian Figure 3 observational tables")
  return Json.mkObj [
    ("graph", graphJson label graph),
    ("policy_graph", graphJson label policyGraph),
    ("retained_actions", toJson (retainedActions.map label)),
    ("retained_covariates", toJson (retainedCovariates.map label)),
    ("observed_joint", Json.mkObj (cells.map fun c => (cellKey c, toJson (rational (observedCell false c))))),
    ("identity_policy_value", toJson (rational value)),
    ("flipped_middle_policy_value", toJson (rational (policyValue false true))),
    ("atomic_query", Json.mkObj [
      ("do", Json.mkObj [("X1", toJson (1 : Nat)), ("X2", toJson (0 : Nat)), ("X3", toJson (1 : Nat))]),
      ("event", Json.mkObj (["Y", "Z1", "Z2", "Z3"].map fun v => (v, toJson (1 : Nat)))),
      ("model_probabilities", toJson (atomic.map rational))
    ])
  ]

end TianReplay

namespace TransportReplay

open OpenCausalScience.Papers.PearlBareinboim2014.Figure4A

private def label (v : Fin 4) : String := #["S", "Z", "X", "Y"][v.val]'v.isLt

private def arm (supported : Bool) : Json :=
  let bits := [false, true]
  Json.mkObj [
    ("source_joint", toJson (bits.map fun z => bits.map fun y => rational (sourceArmCell supported true z y))),
    ("transported_risk", toJson ((transportedRisk supported true).map rational))
  ]

def fixture : IO Json := do
  let targetWeights := [targetWeight false, targetWeight true]
  let targetRisks := [targetRisk false true, targetRisk true true]
  unless sAdmissible true && !sAdmissible false && targetWeights == [1/4, 3/4] &&
      transportedRisk true true == some (2/3) && transportedRisk false true == none &&
      targetRisks == [2/3, 5/12] do
    throw (IO.userError "Unexpected Pearl–Bareinboim Figure 4(a) query values")
  return Json.mkObj [
    ("graph", graphJson label figure4a),
    ("intervention_graph", graphJson label interventionGraph),
    ("s_admissible_with_z", toJson (sAdmissible true)),
    ("s_admissible_without_z", toJson (sAdmissible false)),
    ("x", toJson (1 : Nat)),
    ("target_z_weights", toJson (targetWeights.map rational)),
    ("supported", arm true),
    ("unsupported", arm false),
    ("unsupported_model_target_risks", toJson (targetRisks.map rational))
  ]

end TransportReplay

#eval do
  let tian ← TianReplay.fixture
  let transport ← TransportReplay.fixture
  IO.println (Json.mkObj [("tian_2008", tian), ("pearl_bareinboim_2014", transport)]).compress
