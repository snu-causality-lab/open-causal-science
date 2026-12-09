import Lean
import OpenCausalScience.Graph.SeparatorBoundary
import OpenCausalScience.Papers.LevitzEtAl2001.Table2

/-! Finite CGA fixtures for LWF moralization, corrected AMP p-separation,
and Javidian–Valtorta restricted minimal separators. -/

open OpenCausalScience
open OpenCausalScience.Papers

private def lineEdge {n : Nat} (lines : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  lines.contains (u, v) || lines.contains (v, u)

private def chainGraph {n : Nat} (arrows lines : List (Fin n × Fin n))
    (rank : Fin n → Nat) (irreflexive : ∀ v, lineEdge lines v v = false)
    (level : ∀ u v, lineEdge lines u v = true → rank u = rank v)
    (increases : ∀ u v, arrows.contains (u, v) = true → rank u < rank v) :
    ChainGraph n where
  line := lineEdge lines
  arrow u v := arrows.contains (u, v)
  rank := rank
  line_symm _ _ := Bool.or_comm _ _
  line_irrefl := irreflexive
  line_level := level
  arrow_increases := increases

private def lineParent : ChainGraph 4 :=
  chainGraph [(3, 1)] [(0, 1), (1, 2)] (fun v => if v == 3 then 0 else 1)
    (by decide) (by decide) (by decide)

private def componentCollider : ChainGraph 4 :=
  chainGraph [(0, 1), (3, 2)] [(1, 2)] (fun v => if v == 0 || v == 3 then 0 else 1)
    (by decide) (by decide) (by decide)

private def branchedChain : ChainGraph 5 :=
  chainGraph [(0, 1), (2, 3), (4, 3)] [(1, 2), (1, 4)]
    (fun v => if v == 0 then 0 else if v == 3 then 2 else 1)
    (by decide) (by decide) (by decide)

private def label {n : Nat} (v : Fin n) : String :=
  (["A", "B", "C", "D", "E"] : List String)[v.val]?.getD (toString v.val)

private def graphJson {n : Nat} (id : String) (G : ChainGraph n) : Lean.Json :=
  let vertices := List.finRange n
  let edges (edge : Fin n → Fin n → Bool) := vertices.flatMap fun u =>
    (vertices.filter (edge u)).map fun v => [label u, label v]
  Lean.Json.mkObj [
    ("id", Lean.toJson id),
    ("vertices", Lean.toJson (vertices.map label)),
    ("directed", Lean.toJson (edges G.arrow)),
    ("undirected", Lean.toJson (edges fun u v => decide (u < v) && G.line u v))
  ]

private def query {n : Nat} (x y : Fin n) (cond : List (Fin n)) : ChainGraph.CIStatement n :=
  ⟨ChainGraph.singleton x, ChainGraph.singleton y, cond.contains⟩

-- Visit simple skeleton trails, applying the corrected Table 2 at each interior.
private def ampConnected {n : Nat} (G : ChainGraph n) (cond : ChainGraph.Vertices n)
    (target : Fin n) : Nat → List (Fin n) → Bool
  | 0, _ | _ + 1, [] => false
  | fuel + 1, current :: earlier =>
    current == target || (List.finRange n).any fun next =>
      !(current :: earlier).contains next &&
      Frydenberg1990.MoralSeparation.adjacent G current next &&
      (match earlier with
        | [] => true
        | previous :: _ => LevitzEtAl2001.Table2.interiorActive G cond previous current next) &&
      ampConnected G cond target fuel (next :: current :: earlier)

private def separationRow {n : Nat} (id : String) (G : ChainGraph n) (x y : Fin n)
    (cond : List (Fin n)) (expectedLwf expectedAmp : Bool) : IO Lean.Json := do
  let lwf := Frydenberg1990.MoralSeparation.separated G (query x y cond)
  let amp := !ampConnected G cond.contains y n [x]
  unless lwf == expectedLwf && amp == expectedAmp do
    throw (IO.userError s!"{id}: unexpected LWF or AMP separation given {cond.map label}")
  return Lean.Json.mkObj [
    ("graph", Lean.toJson id),
    ("left", Lean.toJson (label x)), ("right", Lean.toJson (label y)),
    ("conditioned", Lean.toJson (cond.map label)),
    ("expected_lwf_separated", Lean.toJson expectedLwf),
    ("expected_amp_separated", Lean.toJson expectedAmp)
  ]

private def restrictedSeparator {n : Nat} (G : ChainGraph n) (x y : Fin n)
    (allowed : List (Fin n)) : Option (List (Fin n)) :=
  let endpoints := query x y []
  let adjacency := Frydenberg1990.MoralSeparation.moralEdge G endpoints
  let candidates := fun v => allowed.contains v &&
    Frydenberg1990.MoralSeparation.relevant G endpoints v
  (SeparatorBoundary.findMinimalSeparator adjacency endpoints.left endpoints.right
    (fun _ => false) candidates).map fun found => (List.finRange n).filter found

private def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | v :: rest => let smaller := sublists rest; smaller ++ smaller.map (v :: ·)

private def minimalLwfSeparators {n : Nat} (G : ChainGraph n) (x y : Fin n)
    (allowed : List (Fin n)) : List (List (Fin n)) :=
  let separates := fun cond => Frydenberg1990.MoralSeparation.separated G (query x y cond)
  let separators := (sublists allowed).filter separates
  separators.filter fun z =>
    !(separators.any fun other => decide (other.length < z.length) && other.all z.contains)

private def separatorRow {n : Nat} (id : String) (G : ChainGraph n) (x y : Fin n)
    (allowed : List (Fin n)) (expected : List (List (Fin n))) : IO Lean.Json := do
  let minimal := minimalLwfSeparators G x y allowed
  unless expected.all minimal.contains && minimal.all expected.contains do
    throw (IO.userError s!"{id}: unexpected minimal separators with allowed {allowed.map label}")
  let result := restrictedSeparator G x y allowed
  unless (match result with | none => expected.isEmpty | some z => expected.contains z) do
    throw (IO.userError s!"{id}: unexpected boundary-search result")
  return Lean.Json.mkObj [
    ("graph", Lean.toJson id),
    ("left", Lean.toJson (label x)), ("right", Lean.toJson (label y)),
    ("allowed", Lean.toJson (allowed.map label)),
    ("expected_minimal_separators", Lean.toJson (expected.map fun z => z.map label)),
    ("lean_result", Lean.toJson (result.map fun z => z.map label))
  ]

#eval do
  let flag := AnderssonEtAl2001.Flag.graph
  let separationQueries ← List.mapM id [
    separationRow "flag" flag 0 2 [] false true,
    separationRow "flag" flag 0 2 [1] true false,
    separationRow "line_parent" lineParent 0 2 [1] true false,
    separationRow "line_parent" lineParent 0 2 [1, 3] true true,
    separationRow "component_collider" componentCollider 0 3 [] true true,
    separationRow "component_collider" componentCollider 0 3 [1] false true,
    separationRow "component_collider" componentCollider 0 3 [1, 2] false false,
    separationRow "branched_chain" branchedChain 0 3 [] false true
  ]
  let separatorQueries ← List.mapM id [
    separatorRow "component_collider" componentCollider 0 3 [1] [[]],
    separatorRow "branched_chain" branchedChain 0 3 [1, 2, 4] [[1], [2, 4]],
    separatorRow "branched_chain" branchedChain 0 3 [2, 4] [[2, 4]],
    separatorRow "branched_chain" branchedChain 0 3 [2] []
  ]
  IO.println (Lean.Json.mkObj [
    ("graphs", Lean.toJson [
      graphJson "flag" flag, graphJson "line_parent" lineParent,
      graphJson "component_collider" componentCollider,
      graphJson "branched_chain" branchedChain
    ]),
    ("separation_queries", Lean.toJson separationQueries),
    ("separator_queries", Lean.toJson separatorQueries)
  ]).compress
