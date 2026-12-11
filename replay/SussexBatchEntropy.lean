import Lean
import OpenCausalScience.Papers.SussexEtAl2021.BatchEntropy

/-! Exact joint outcome counts for CGA's Sussex batch example. -/

open OpenCausalScience.Papers.SussexEtAl2021.BatchEntropy

private def labels (target : Target) : List String :=
  target.map fun vertex => (["A", "B", "C"] : List String)[vertex]?.getD (toString vertex)

private def candidateJson (batch : List Target) (target : Target) : Lean.Json :=
  let counts := sortedCounts triangleCandidates (batch ++ [target])
  Lean.Json.mkObj [
    ("target", Lean.toJson (labels target)),
    ("block_counts", Lean.toJson counts),
    ("entropy_key", Lean.toJson (entropyKey counts))
  ]

private def roundJson (batch pool : List Target) : Lean.Json :=
  Lean.Json.mkObj [
    ("selected_before", Lean.toJson (batch.map labels)),
    ("candidates", Lean.toJson (pool.map (candidateJson batch))),
    ("winner", Lean.toJson ((nextTarget triangleCandidates batch pool).map labels))
  ]

#eval do
  let selected := selectBatch triangleCandidates 2 trianglePool
  let finalCounts := sortedCounts triangleCandidates selected
  IO.println (Lean.Json.mkObj [
    ("vertices", Lean.toJson (labels [0, 1, 2])),
    ("undirected", Lean.toJson (triangleEdges.map fun (u, v) => labels [u, v])),
    ("dag_count", Lean.toJson triangleCandidates.length),
    ("budget", Lean.toJson (2 : Nat)),
    ("max_target_size", Lean.toJson (2 : Nat)),
    ("rounds", Lean.toJson [roundJson [] trianglePool, roundJson [[0, 1]] [[0], [2]]]),
    ("selected", Lean.toJson (selected.map labels)),
    ("final_block_counts", Lean.toJson finalCounts),
    ("mass_denominator", Lean.toJson triangleCandidates.length)
  ]).compress
