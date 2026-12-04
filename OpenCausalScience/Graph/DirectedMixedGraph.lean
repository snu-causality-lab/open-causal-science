module
public import OpenCausalScience.Graph.MixedGraph

/-! Finite directed mixed graphs constructed from directed and bidirected arcs.
Parallel marks remain available when the two lists share a pair. -/

namespace OpenCausalScience.MixedGraph

@[expose] public section

def graphEdge {n : Nat} (directed bidirected : List (Fin n × Fin n))
    (u : Fin n) (a : Bool) (v : Fin n) (b : Bool) : Bool :=
  (u != v) && (match a, b with
    | false, true => directed.contains (u, v)
    | true, false => directed.contains (v, u)
    | true, true => bidirected.contains (u, v) || bidirected.contains (v, u)
    | false, false => false)

def ofArcs {n : Nat} (directed bidirected : List (Fin n × Fin n)) : MixedGraph n where
  edge := graphEdge directed bidirected
  symmetric := by
    intro u a v b
    have distinct : (u != v) = (v != u) := by
      have equal : (u == v) = (v == u) := BEq.comm
      exact congrArg (! ·) equal
    cases a <;> cases b <;> simp [graphEdge, distinct, Bool.or_comm]
  loop_free := by
    intro u a b
    simp [graphEdge]
  no_arrow_of_undirected := by
    intro u v w mark edge
    simp [graphEdge] at edge

def vertices {n : Nat} (xs : List (Fin n)) : Fin n → Bool := xs.contains

end
end OpenCausalScience.MixedGraph
