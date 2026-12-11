import Lean.Data.Json
import OpenCausalScience.Papers.ChooEtAl2022.WeightedStar
import OpenCausalScience.Papers.WienobstEtAl2023.InterventionalComponentProduct

/-! Ideal singleton interventions on an out-star and on a disconnected
CPDAG with two different nontrivial component products. -/

open Lean (Json toJson)

private def edges {n : Nat} (arrows : List (Fin n × Fin n)) : List (List Nat) :=
  arrows.map fun (u, v) => [u.val, v.val]

private def vertices {n : Nat} (nodes : List (Fin n)) : List Nat :=
  nodes.map Fin.val

namespace ChooEtAlReplay

open OpenCausalScience.Papers.ChooEtAl2022.WeightedStar

private def objective (cost : Fin 4 → Nat) : Json :=
  let sets := weightMinimizers cost
  Json.mkObj [
    ("minimizers", toJson (sets.map vertices)),
    ("value", toJson (sets.head?.map fun selected => (selected.map cost).sum))
  ]

def fixture : Json :=
  Json.mkObj [
    ("vertices", toJson (vertices (List.finRange 4))),
    ("directed_edges", toJson (edges ((List.finRange 4).flatMap fun u =>
      ((List.finRange 4).filter (star.edge u)).map fun v => (u, v)))),
    ("covered_edges", toJson (edges coveredEdges)),
    ("verification", .arr ((candidateSets.map fun selected => Json.mkObj [
      ("targets", toJson (vertices selected)),
      ("verifies", toJson (verifyingTest selected))
    ]).toArray)),
    ("verifying_count", toJson verifyingSets.length),
    ("costs", toJson ((List.finRange 4).map starWeight)),
    ("cardinality", objective (fun _ => 1)),
    ("sum_of_costs", objective starWeight),
    ("alpha_one_beta_one", objective (fun v => starWeight v + 1))
  ]

end ChooEtAlReplay

namespace ComponentProductReplay

open OpenCausalScience.Papers.WienobstEtAl2023.InterventionalComponentProduct

private def block (parents : List (Fin 5)) : Json :=
  let dags := outcomeBlock parents
  let components := unresolvedComponentCounts parents
  let mass : Rat := (dags.length : Rat) / (dagOrientations.length : Rat)
  Json.mkObj [
    ("parents", toJson (vertices parents)),
    ("dags", toJson (dags.map edges)),
    ("dag_count", toJson dags.length),
    ("remaining_undirected", toJson (edges (unresolvedEdges dags))),
    ("nonsingleton_component_factors", toJson components),
    ("component_product", toJson components.prod),
    ("entropy_input_mass", toJson s!"{mass.num}/{mass.den}")
  ]

def fixture : Json :=
  Json.mkObj [
    ("vertices", toJson (vertices (List.finRange 5))),
    ("observational_undirected", toJson (edges pathAndEdge)),
    ("target", toJson (0 : Nat)),
    ("observational_dag_count", toJson dagOrientations.length),
    ("largest_block", toJson (blockCounts.foldl max 0)),
    ("outcomes", .arr (blockParents.map block).toArray)
  ]

end ComponentProductReplay

#eval IO.println (Json.mkObj [
  ("choo_et_al_2022", ChooEtAlReplay.fixture),
  ("wienobst_et_al_2023", ComponentProductReplay.fixture)
]).compress
