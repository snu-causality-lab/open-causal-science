module
public import OpenCausalScience.Graph.MixedSeparationExecutable
public import OpenCausalScience.Graph.DirectedMixedGraph
public import OpenCausalScience.Papers.TianPearl2003.IdentifyRecurrence

/-! Hu and Evans (UAI 2020), Lemma 3.7 and Algorithm 2. A projected
directed edge comes from a singleton head's tail. Projected bidirected
edges are the two-vertex heads. -/

namespace OpenCausalScience.Papers.HuEvans2020.AncestralProjection

open TianPearl2003.IdentifyRecurrence (ancestors district)
open MixedGraph (ofArcs vertices)

@[expose] public section

variable {n : Nat}

def singletonTail (G : MixedGraph n) (v : Fin n) : List (Fin n) :=
  let all := List.finRange n
  let within := district G (ancestors G all [v]) v
  all.filter fun u => u != v &&
    (within.contains u || within.any (fun w => G.edge u false w true))

def twoVertexHead (G : MixedGraph n) (u v : Fin n) : Bool :=
  let all := List.finRange n
  u != v && !(ancestors G all [u]).contains v && !(ancestors G all [v]).contains u &&
    (district G (ancestors G all [u, v]) u).contains v

def project (G : MixedGraph n) : MixedGraph n :=
  let all := List.finRange n
  let directed := all.flatMap fun v => (singletonTail G v).map (·, v)
  let bidirected := all.flatMap fun u => (all.filter (twoVertexHead G u)).map (u, ·)
  ofArcs directed bidirected

namespace Figure2I

/-- The paper numbers these four vertices 1 through 4. -/
def input : MixedGraph 4 := ofArcs [(3, 0), (2, 1)] [(0, 2), (2, 3), (3, 1)]

def expected : MixedGraph 4 := ofArcs [(3, 0), (2, 1)] [(0, 2), (2, 3), (3, 1), (0, 1)]

theorem projected_edges : ∀ (u v : Fin 4) (a b : Bool),
    (project input).edge u a v b = expected.edge u a v b := by
  decide +kernel

section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- All distinct singleton endpoints and disjoint conditioning sets. -/
theorem same_separation : ∀ (u v : Fin 4) (conditioning : BitVec 4),
    u = v ∨ conditioning[u.val] = true ∨ conditioning[v.val] = true ∨
      input.mSeparated (vertices [u]) (vertices [v]) (fun i => conditioning[i.val]) =
        expected.mSeparated (vertices [u]) (vertices [v]) (fun i => conditioning[i.val]) := by
  apply of_decide_eq_true
  cbv

end
end Figure2I
end
end OpenCausalScience.Papers.HuEvans2020.AncestralProjection
