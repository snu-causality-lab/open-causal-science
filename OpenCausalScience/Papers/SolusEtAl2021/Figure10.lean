module
public import OpenCausalScience.Papers.LamEtAl2022.PMinimality

/-! # The four-variable CI oracle in Solus, Wang and Uhler

Appendix B.5, Figure 10 of arXiv:1702.03530v4. The independence oracle
is the displayed list of three statements and their symmetric versions.
-/

namespace OpenCausalScience.Papers.SolusEtAl2021.Figure10

open Discovery LamEtAl2022 RaskuttiUhler2018

@[expose] public section

abbrev Vertex := Fin 4
abbrev Order := List Vertex

def independent : CIOracle 4 := fun x y cond =>
  let pair := (min x y, max x y)
  let given := (List.finRange 4).filter cond
  ((pair == (0, 1)) && (given == [3])) ||
    ((pair == (0, 2)) && (given == [1])) ||
    ((pair == (1, 3)) && (given == [0, 2]))

def key (order : Order) : List (Vertex × Vertex) := graphKey independent order

def start : Order := [0, 3, 1, 2]
def afterFirst : Order := [3, 0, 1, 2]
def afterSecond : Order := [1, 3, 0, 2]

def swaps : Order → List Order
  | [] => []
  | [_] => []
  | a :: b :: rest => (b :: a :: rest) :: (swaps (b :: rest)).map (a :: ·)

def edgeTargets (order : Order) : List Order :=
  ((allOrders 4).filter fun p => key p == key order).flatMap swaps

def reversedEdge (G : DAG 4) (a b u v : Vertex) : Bool :=
  if (u == a && v == b) then false
  else if (u == b && v == a) then true
  else G.edge u v

def extendsReverse (G : DAG 4) (a b : Vertex) (order : Order) : Bool :=
  (vertexPairs 4).all fun (u, v) =>
    !reversedEdge G a b u v || decide (order.idxOf u < order.idxOf v)

def triangleTargets (order : Order) : List Order :=
  let G := graph independent order
  ((vertexPairs 4).filter fun (a, b) => eligible .covered G a b).flatMap fun (a, b) =>
    (allOrders 4).filter (extendsReverse G a b)

def plateau : List Order := [start, afterFirst, afterSecond]

def hasImprovement (order : Order) : Bool :=
  (Search.firstImprovement edgeTargets (fun p => (key p).length) key 5 [key order] order).isSome

theorem triangle_plateau_closed :
    plateau.all (fun p => (key p).length == 5 &&
      (triangleTargets p).all fun q => plateau.any fun r => key q == key r) = true := by
  decide +kernel

theorem plateau_moves :
    (triangleTargets start).any (fun p => key p == key afterFirst) = true ∧
    (triangleTargets afterFirst).any (fun p => key p == key afterSecond) = true := by
  decide +kernel

theorem four_edge_minimum :
    (allOrders 4).any (fun p => (key p).length == 4) = true ∧
    (allOrders 4).all (fun p => decide (4 ≤ (key p).length)) = true := by
  decide +kernel

def skeleton (G : DAG 4) (a b : Vertex) : Bool := G.edge a b || G.edge b a

def unshieldedCollider (G : DAG 4) (a b c : Vertex) : Bool :=
  a != c && G.edge a b && G.edge c b && !skeleton G a c

def sameSkeletonAndUnshieldedColliders (G H : DAG 4) : Bool :=
  (vertexPairs 4).all fun (a, b) =>
    (skeleton G a b == skeleton H a b) &&
      (List.finRange 4).all fun c => unshieldedCollider G a b c == unshieldedCollider H a b c

theorem minimum_orders_share_skeleton_and_colliders :
    (allOrders 4).all (fun p => (key p).length != 4 ||
      sameSkeletonAndUnshieldedColliders (graph independent p)
        (graph independent [0, 1, 2, 3])) = true := by
  decide +kernel

theorem printed_order_has_six_edges : (key [1, 0, 3, 2]).length = 6 := by
  decide +kernel

theorem adjacent_search_improves_or_is_minimum :
    (allOrders 4).all (fun p => (key p).length == 4 || hasImprovement p) = true := by
  decide +kernel

end

end OpenCausalScience.Papers.SolusEtAl2021.Figure10
