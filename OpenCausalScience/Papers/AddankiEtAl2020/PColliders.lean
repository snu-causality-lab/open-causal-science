module
public import OpenCausalScience.Graph.DSeparation

/-! # Explicit latent-root paths for p-colliders

This module checks graph fixtures for the Definition 4.2 query in
Addanki et al. (ICML 2020), §4.
https://proceedings.mlr.press/v119/addanki20a/addanki20a.pdf
-/

namespace OpenCausalScience.Papers.AddankiEtAl2020.PColliders

@[expose] public section

variable {n : Nat}

def endpointParents (G : DAG n) (observed : Fin n → Bool) (left right : Fin n) :
    List (Fin n) :=
  (List.finRange n).filter fun v => observed v && (G.edge v left || G.edge v right)

def semimarkovianRoots (G : DAG n) (observed : Fin n → Bool) : Bool :=
  (List.finRange n).all fun v => observed v ||
    (!(List.finRange n).any (fun u => G.edge u v) &&
      ((List.finRange n).filter (G.edge v)).length == 2 &&
      ((List.finRange n).filter (G.edge v)).all observed)

def pathHasCollider (G : DAG n) (collider : Fin n) : List (Fin n) → Bool
  | prev :: (tail@(here :: next :: _)) =>
    (collider == here && G.edge prev here && G.edge next here) ||
      pathHasCollider G collider tail
  | _ => false

def skeletonSuffixes (G : DAG n) (target : Fin n) :
    Nat → Fin n → List (Fin n) → List (List (Fin n))
  | 0, _, _ => []
  | fuel + 1, current, available =>
    if current == target then [[current]]
    else available.flatMap fun next =>
      if G.edge current next || G.edge next current then
        (skeletonSuffixes G target fuel next (available.filter (· != next))).map (current :: ·)
      else []

def skeletonPaths (G : DAG n) (left right : Fin n) : List (List (Fin n)) :=
  skeletonSuffixes G right n left ((List.finRange n).filter (· != left))

/-- The graph query uses the reflexive ancestral closure of the observed
endpoint parents. Both incoming arrows must occur on the same complete path. -/
def pColliders (G : DAG n) (observed : Fin n → Bool) (left right : Fin n) : List (Fin n) :=
  let ancestors := G.conditioningAncestors (endpointParents G observed left right)
  let paths := skeletonPaths G left right
  (List.finRange n).filter fun v =>
    observed v && (v != left) && (v != right) && ancestors.contains v &&
    paths.any (pathHasCollider G v)

/-! ## Finite examples -/

/-- Vertex order is `i, a, k, b, p, j, L1, L2`. The two latent roots
expand the dotted paths of Figure 1 in the CGA example. -/
def figureOne (withAncestry : Bool) : DAG 8 where
  edge u v :=
    ([(6, 0), (6, 1), (1, 2), (3, 2), (7, 3), (7, 5), (4, 5)] :
      List (Fin 8 × Fin 8)).contains (u, v) ||
      (withAncestry && (u, v) == (2, 4))
  rank v := ([1, 1, 2, 1, 3, 4, 0, 0] : List Nat)[v.val]?.getD 0
  edge_increases := by
    cases withAncestry <;> decide

def observedFigureOne (v : Fin 8) : Bool := decide (v.val < 6)

theorem figure_one_pcolliders :
    semimarkovianRoots (figureOne true) observedFigureOne = true ∧
    pColliders (figureOne true) observedFigureOne 0 5 = [2] ∧
    pColliders (figureOne true) observedFigureOne 5 0 = [2] ∧
    pColliders (figureOne false) observedFigureOne 0 5 = [] := by cbv <;> decide

/-- The arrows entering `k` exist, but neither complete simple path
from `i` to `j` uses both of them. -/
def repeatedRoute : DAG 6 where
  edge u v :=
    ([(0, 1), (1, 2), (1, 3), (3, 2), (2, 4), (4, 5)] :
      List (Fin 6 × Fin 6)).contains (u, v)
  rank v := ([0, 1, 3, 2, 4, 5] : List Nat)[v.val]?.getD 0
  edge_increases := by cbv <;> decide

theorem repeated_route_is_not_a_witness :
    (repeatedRoute.conditioningAncestors (endpointParents repeatedRoute (fun _ => true) 0 5)).contains 2 = true ∧
    repeatedRoute.edge 1 2 = true ∧ repeatedRoute.edge 3 2 = true ∧
    pColliders repeatedRoute (fun _ => true) 0 5 = [] := by cbv <;> decide

end
end OpenCausalScience.Papers.AddankiEtAl2020.PColliders
