import Lean
import OpenCausalScience.Papers.HeGeng2008.SingletonPartitions

open OpenCausalScience.Papers.HeGeng2008.SingletonPartitions

private def outcomeJson (block : Outcome) : Lean.Json :=
  Lean.Json.mkObj [
    ("parents", Lean.toJson block.parents),
    ("dag_ids", Lean.toJson block.dagIds),
    ("mass_numerator", Lean.toJson block.dagIds.length)
  ]

private def targetJson (target : Nat) (blocks : List Outcome) : Lean.Json :=
  Lean.Json.mkObj [
    ("target", Lean.toJson target),
    ("outcomes", Lean.toJson (blocks.map outcomeJson)),
    ("mass_denominator", Lean.toJson (outcomeSizes blocks).sum),
    ("largest_block", Lean.toJson (largestBlock blocks)),
    ("entropy_product", Lean.toJson (entropyProduct blocks))
  ]

private def graphJson (id : String) (vertices targets : List Nat)
    (undirected directed : List Arrow) (dagIds masks : List Nat)
    (outcomesAt : Nat → List Outcome) : Lean.Json :=
  let edges (arrows : List Arrow) := arrows.map fun (u, v) => [u, v]
  Lean.Json.mkObj [
    ("id", Lean.toJson id),
    ("vertices", Lean.toJson vertices),
    ("undirected", Lean.toJson (edges undirected)),
    ("directed", Lean.toJson (edges directed)),
    ("dag_ids", Lean.toJson dagIds),
    ("dag_masks", Lean.toJson masks),
    ("targets", Lean.toJson (targets.map fun v => targetJson v (outcomesAt v)))
  ]

#eval IO.println (Lean.Json.mkObj [
  ("graphs", Lean.toJson [
    graphJson "figure_3" figure3Vertices figure3Vertices figure3Skeleton []
      ((List.range 12).map (· + 1)) figure4Masks figure3Outcomes,
    graphJson "figure_1_table_7" (treeVertices ++ [5]) treeVertices treeSkeleton
      figure1FixedArrows (List.range 4) figure2Masks treeOutcomes
  ])
]).compress
