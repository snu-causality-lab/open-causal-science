module
public import OpenCausalScience.Papers.RaskuttiUhler2018.SparsestPermutation

/-! Wienöbst, Bannach and Liśkiewicz (JMLR 2023), Examples 4 and 5.
Enumerate topological orders of the skeleton's orientations and count
distinct arrow lists with no unshielded collider. -/

namespace OpenCausalScience.Papers.WienobstEtAl2023.Example4

open RaskuttiUhler2018 (allOrders)

@[expose] public section

variable {n : Nat}

def orientation (edges : List (Fin n × Fin n)) (order : List (Fin n)) :
    List (Fin n × Fin n) :=
  edges.map fun (u, v) => if order.idxOf u < order.idxOf v then (u, v) else (v, u)

def unshieldedColliderFree (edges arrows : List (Fin n × Fin n)) : Bool :=
  (List.finRange n).all fun v =>
    let parents := (arrows.filter (fun arrow => arrow.2 == v)).map Prod.fst
    parents.all fun u => parents.all fun w =>
      u == w || edges.contains (u, w) || edges.contains (w, u)

def colliderFreeOrders (edges : List (Fin n × Fin n)) : List (List (Fin n × Fin n)) :=
  ((allOrders n).map (orientation edges)).filter (unshieldedColliderFree edges)

def publishedEdges : List (Fin 6 × Fin 6) :=
  [(0, 1), (0, 2), (1, 2), (1, 3), (1, 4), (2, 3),
   (2, 4), (3, 4), (1, 5), (2, 5), (4, 5)]

section
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000

theorem example4_count : (colliderFreeOrders publishedEdges).eraseDups.length = 54 := by
  cbv

end

/-- Different vertex permutations can induce the same DAG even after
discarding orientations with an unshielded collider. -/
theorem path_order_multiplicities :
    let path : List (Fin 3 × Fin 3) := [(0, 1), (1, 2)]
    let accepted := colliderFreeOrders path
    accepted.count [(0, 1), (1, 2)] = 1 ∧
      accepted.count [(1, 0), (1, 2)] = 2 ∧
      accepted.count [(1, 0), (2, 1)] = 1 ∧
      accepted.eraseDups.length = 3 := by
  decide +kernel

end
end OpenCausalScience.Papers.WienobstEtAl2023.Example4
