import Lean
import OpenCausalScience.Papers.LindgrenEtAl2018.SparseDesign

/-! Reproduce the Lindgren et al. (2018) Theorem 11 witness for CGA. -/

open OpenCausalScience.Papers.LindgrenEtAl2018.SparseDesign

private def labels (vertices : List V) : List Nat := vertices.map Fin.val

#eval do
  let n := 37
  let k := 3
  let tau := centerCover.length
  let classes := [1, 1]
  let m := algorithmTargets.length
  let opt := optimalTargets.length
  let nonisolated := support.length
  let printedFactor := n + k * (degree + 1) * degree
  let printedBoundHolds := decide (m * n ≤ printedFactor * opt)
  unless (nonisolated == 6 && degree == 3 && tau == 2 && blockCount k classes == m &&
      m == 2 && opt == 1 && !printedBoundHolds) do
    throw (IO.userError "Lindgren fixture differs from the checked witness")
  IO.println (Lean.Json.mkObj [
    ("vertex_count", Lean.toJson n),
    ("edges", Lean.toJson (edges.map fun (edge : V × V) => [edge.1.val, edge.2.val])),
    ("nonisolated_vertices", Lean.toJson (labels support)),
    ("max_degree", Lean.toJson degree),
    ("target_limit", Lean.toJson k),
    ("algorithm_2", Lean.Json.mkObj [
      ("minimum_cover", Lean.toJson (labels centerCover)),
      ("color_class_sizes", Lean.toJson classes),
      ("targets", Lean.toJson (algorithmTargets.map labels)),
      ("count", Lean.toJson m)]),
    ("optimum", Lean.Json.mkObj [
      ("targets", Lean.toJson (optimalTargets.map labels)),
      ("count", Lean.toJson opt)]),
    ("printed_theorem_11", Lean.Json.mkObj [
      ("factor_numerator", Lean.toJson printedFactor),
      ("factor_denominator", Lean.toJson n),
      ("bound_holds", Lean.toJson printedBoundHolds)]),
    ("support_based_bounds", Lean.Json.mkObj [
      ("floor_count", Lean.toJson (classes.length + (tau - classes.length) / k)),
      ("ceiling_plus_rounding_count", Lean.toJson (chunks k tau + classes.length - 1)),
      ("factor_using_color_count_numerator",
        Lean.toJson (nonisolated + k * (degree + 1) * (classes.length - 1))),
      ("factor_using_max_degree_numerator", Lean.toJson (nonisolated + k * (degree + 1) * degree)),
      ("factor_denominator", Lean.toJson nonisolated)])
    ]).compress
