module
public import OpenCausalScience.Graph.DirectedMixedGraph
public import OpenCausalScience.Graph.MixedSeparationExecutable

/-! Finite checks of Definition 2.1, AR1–AR3 and the R0/R1 premises in
Anand et al., Columbia CausalAI Technical Report R-149 (May 2026).
The oracle operates on whole blocks of the micrograph.
-/

namespace OpenCausalScience.Papers.AnandEtAl2026.SeparatorsAndR1

open OpenCausalScience.MixedGraph

@[expose] public section

structure ClusteredGraph (n k : Nat) where
  graph : OpenCausalScience.MixedGraph n
  cluster : Fin n → Fin k

variable {n k : Nat}

def ClusteredGraph.members (G : ClusteredGraph n k) (blocks : List (Fin k)) :
    Fin n → Bool :=
  fun v => blocks.contains (G.cluster v)

def ClusteredGraph.separated (G : ClusteredGraph n k) (x y : Fin k)
    (conditioning : List (Fin k)) : Bool :=
  G.graph.mSeparated (G.members [x]) (G.members [y]) (G.members conditioning)

def subsets (blocks : List (Fin k)) : List (List (Fin k)) :=
  match blocks with
  | [] => [[]]
  | b :: rest =>
    let tail := subsets rest
    tail ++ tail.map (b :: ·)

def ClusteredGraph.separators (G : ClusteredGraph n k) (x y : Fin k) :
    List (List (Fin k)) :=
  (subsets ((List.finRange k).filter (fun z => z != x && z != y))).filter
    (G.separated x y)

def ClusteredGraph.minimalSeparators (G : ClusteredGraph n k) (x y : Fin k) :
    List (List (Fin k)) :=
  let candidates := G.separators x y
  candidates.filter fun s =>
    !(candidates.any fun t => decide (t.length < s.length) && t.all s.contains)

def ClusteredGraph.oracleAdjacent (G : ClusteredGraph n k) (x y : Fin k) : Bool :=
  x != y && (G.separators x y).isEmpty

inductive IndependenceArc where
  | marginallyConnecting
  | conditionallyConnecting
  | neverConnecting
  deriving DecidableEq, BEq

def ClusteredGraph.arc (G : ClusteredGraph n k) (x z y : Fin k)
    (separator : List (Fin k)) : IndependenceArc :=
  if separator.contains z then .marginallyConnecting
  else if G.separated x y (z :: separator) then .neverConnecting
  else .conditionallyConnecting

/-- Enumerate the cross-block directed edges. Equal source and target
blocks are ignored in the quotient. -/
def ClusteredGraph.quotientDirected (G : ClusteredGraph n k) :
    List (Fin k × Fin k) :=
  (List.finRange k).flatMap fun x =>
    ((List.finRange k).filter fun y => x != y &&
      (List.finRange n).any fun u => G.cluster u == x &&
        (List.finRange n).any fun v => G.cluster v == y && G.graph.edge u false v true
    ).map (x, ·)

def ClusteredGraph.blocksNonempty (G : ClusteredGraph n k) : Bool :=
  (List.finRange k).all fun x => (List.finRange n).any (G.members [x])

def ClusteredGraph.singleton (G : ClusteredGraph n k) (x : Fin k) : Bool :=
  ((List.finRange n).countP (G.members [x])) == 1

/-- An R0 arrowhead supported by a conditionally-connecting contrast
and a singleton center in the CI skeleton. The example below has unique
separators for all relevant nonedges. -/
def ClusteredGraph.r0ArrowheadAt (G : ClusteredGraph n k) (left center : Fin k) : Bool :=
  G.singleton center && G.oracleAdjacent left center &&
    (List.finRange k).any fun right =>
      left != right && G.oracleAdjacent center right &&
        (G.minimalSeparators left right).any fun sep =>
          G.arc left center right sep == .conditionallyConnecting

/-- Equal-size ambiguity. Microvertices are a,b₁,b₂,d,c and blocks are A,B,D,C. -/
def equalSize : ClusteredGraph 5 4 where
  graph := ofArcs [(0, 1), (1, 3), (3, 4), (2, 4)] []
  cluster := (#v[0, 1, 1, 2, 3] : Vector (Fin 4) 5).get

/-- Unequal-size ambiguity. Microvertices are a,b₁,b₂,f,d,c and blocks are A,B,F,D,C. -/
def unequalSize : ClusteredGraph 6 5 where
  graph := ofArcs [(0, 1), (0, 3), (1, 4), (3, 4), (4, 5), (2, 5)] []
  cluster := (#v[0, 1, 1, 2, 3, 4] : Vector (Fin 5) 6).get

set_option maxRecDepth 4096 in
theorem equal_size_separator_ambiguity :
    equalSize.separators 0 3 = [[2], [1], [1, 2]] ∧
    equalSize.minimalSeparators 0 3 = [[2], [1]] ∧
    equalSize.oracleAdjacent 0 1 = true ∧ equalSize.oracleAdjacent 1 3 = true ∧
    equalSize.oracleAdjacent 0 3 = false ∧
    equalSize.arc 0 1 3 [1] = .marginallyConnecting ∧
    equalSize.arc 0 1 3 [2] = .neverConnecting ∧
    equalSize.blocksNonempty = true ∧
    equalSize.quotientDirected = [(0, 1), (1, 2), (1, 3), (2, 3)] := by
  repeat' apply And.intro
  all_goals cbv

set_option maxRecDepth 4096 in
theorem unequal_size_separator_ambiguity :
    unequalSize.separators 0 4 = [[3], [2, 3], [1, 3], [1, 2], [1, 2, 3]] ∧
    unequalSize.minimalSeparators 0 4 = [[3], [1, 2]] ∧
    unequalSize.oracleAdjacent 0 1 = true ∧ unequalSize.oracleAdjacent 1 4 = true ∧
    unequalSize.oracleAdjacent 0 4 = false ∧
    unequalSize.arc 0 1 4 [1, 2] = .marginallyConnecting ∧
    unequalSize.arc 0 1 4 [3] = .neverConnecting ∧
    unequalSize.blocksNonempty = true ∧
    unequalSize.quotientDirected = [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (3, 4)] := by
  repeat' apply And.intro
  all_goals cbv

/-- R1 fixture. Microvertices are x,z,y,k₁,u,v,w; quotient blocks are
X,W,Z,K,Y in a topological order. -/
def r1Example : ClusteredGraph 7 5 where
  graph := ofArcs [(0, 3), (3, 2), (4, 2), (1, 5), (6, 1), (6, 2)]
    [(0, 1), (1, 4), (5, 2)]
  cluster := (#v[0, 2, 4, 3, 3, 3, 1] : Vector (Fin 5) 7).get

set_option maxRecDepth 4096 in
theorem r1_admissible_quotient :
    r1Example.blocksNonempty = true ∧
    r1Example.quotientDirected = [(0, 3), (1, 2), (1, 4), (2, 3), (3, 4)] ∧
    ((List.finRange 7).all fun u => (List.finRange 7).all fun v =>
      !r1Example.graph.edge u false v true ||
        decide (r1Example.cluster u < r1Example.cluster v)) = true := by
  exact ⟨by cbv, by cbv, by cbv⟩

set_option maxRecDepth 4096 in
theorem r0_seed_for_r1 :
    r1Example.separators 0 1 = [[]] ∧
    r1Example.oracleAdjacent 0 2 = true ∧ r1Example.oracleAdjacent 1 2 = true ∧
    r1Example.singleton 2 = true ∧
    r1Example.arc 0 2 1 [] = .conditionallyConnecting := by
  repeat' apply And.intro
  all_goals cbv

set_option maxRecDepth 4096 in
theorem r1_skeleton_and_arc :
    r1Example.separators 0 4 = [[1, 2, 3]] ∧
    r1Example.oracleAdjacent 0 4 = false ∧ r1Example.oracleAdjacent 2 4 = true ∧
    r1Example.separated 0 4 [1, 3] = false ∧
    r1Example.arc 0 2 4 [1, 2, 3] = .marginallyConnecting := by
  repeat' apply And.intro
  all_goals cbv

set_option maxRecDepth 4096 in
/-- Starting from the circle skeleton, the R0 evidence fixes the X–Z
arrowhead at Z while the Z–Y endpoint at Z is still a circle. -/
theorem r1_marks_after_r0 :
    r1Example.r0ArrowheadAt 0 2 = true ∧
    r1Example.r0ArrowheadAt 4 2 = false := by
  exact ⟨by cbv, by cbv⟩

def colliderNext (G : OpenCausalScience.MixedGraph n) (s : Arrival n) :
    List (Arrival n) :=
  (allArrivals n).filter fun t => s.2 && G.edge s.1 true t.1 t.2

/-- No collider-only micro-walk from X can end at Y. This rules out
an X–Y primitive inducing path independently of the CI skeleton. -/
theorem r1_no_xy_collider_walk :
    ¬ ∃ first last, first ∈ r1Example.graph.seedArrivals (vertices [0]) ∧
      Reach (fun s t => t ∈ colliderNext r1Example.graph s) first last ∧ last.1 = 2 := by
  rintro ⟨first, ⟨v, mark⟩, seeded, reached, hv⟩
  change v = 2 at hv
  subst v
  have complete (s : Arrival 7) : s ∈ allArrivals 7 := by
    obtain ⟨vertex, arrowhead⟩ := s
    cases arrowhead <;> simp [allArrivals, List.mem_map]
  have absent (head : Bool) :
      (2, head) ∉ exploreStack (colliderNext r1Example.graph) (allArrivals 7)
        (r1Example.graph.seedArrivals (vertices [0])) := by
    cases head <;> apply of_decide_eq_true <;> cbv
  exact absent mark ((mem_exploreStack_iff complete).mpr ⟨first, seeded, reached⟩)

/-- The two length-two walks are simple and have the same ordered projection
Z,K,Y. The first has a collider at v, and the second has u ancestral to y. -/
theorem r1_primitive_inducing_path_witness :
    ([1, 5, 2] : List (Fin 7)).Nodup ∧
    ([1, 4, 2] : List (Fin 7)).Nodup ∧
    ([1, 5, 2] : List (Fin 7)).map r1Example.cluster = [2, 3, 4] ∧
    ([1, 4, 2] : List (Fin 7)).map r1Example.cluster = [2, 3, 4] ∧
    r1Example.graph.edge 1 false 5 true = true ∧
    r1Example.graph.edge 5 true 2 true = true ∧
    r1Example.graph.edge 1 true 4 true = true ∧
    r1Example.graph.edge 4 false 2 true = true := by
  repeat' apply And.intro
  all_goals decide

/-- The singleton z is not ancestral to y or x, and y is not ancestral to z.
The non-ancestry is about microvertices, rather than concatenation of quotient edges. -/
theorem r1_ancestry_obstruction :
    ¬ r1Example.graph.AncestorOf (vertices [2]) 1 ∧
    ¬ r1Example.graph.AncestorOf (vertices [0]) 1 ∧
    ¬ r1Example.graph.AncestorOf (vertices [1]) 2 := by
  have zNotY : (1 : Fin 7) ∉ r1Example.graph.ancestorVertices (vertices [2]) := by
    apply of_decide_eq_true
    cbv
  have zNotX : (1 : Fin 7) ∉ r1Example.graph.ancestorVertices (vertices [0]) := by
    apply of_decide_eq_true
    cbv
  have yNotZ : (2 : Fin 7) ∉ r1Example.graph.ancestorVertices (vertices [1]) := by
    apply of_decide_eq_true
    cbv
  exact ⟨fun h => zNotY ((r1Example.graph.mem_ancestorVertices_iff _ _).mpr h),
    fun h => zNotX ((r1Example.graph.mem_ancestorVertices_iff _ _).mpr h),
    fun h => yNotZ ((r1Example.graph.mem_ancestorVertices_iff _ _).mpr h)⟩

end
end OpenCausalScience.Papers.AnandEtAl2026.SeparatorsAndR1
