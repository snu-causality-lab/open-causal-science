module
public import OpenCausalScience.Papers.JaberEtAl2022.Example3

/-! # Endpoint marks, manipulations and definite m-separation

Jaber, Ribeiro, Zhang and Bareinboim, R-86 (May 2022), §2 and §3.2,
Definitions 3 and 5, Theorem 1, Proposition 2 and Algorithms 1–2.
A finite partial ancestral graph is given by the mark at each endpoint and
by the edges labelled visible in the source drawing. The labels of the
input graph are kept in manipulated and induced subgraphs.

* The X-upper-manipulation deletes the edges into X.
* The X-lower-manipulation deletes the visible edges out of X and replaces
  the other edges out of X by bidirected edges.
* A definite m-connecting path is a definite status path whose definite
  non-colliders are unconditioned and whose colliders are ancestors of the
  conditioning set. Ancestors use directed edges. The search below visits
  the proper simple paths between the two sets.
* Possible ancestors and descendants, circle buckets and pc-components
  follow §2 and Definition 5, and `admissible` is the test of Proposition 2.

The monotone closure and the mark type are those of `Example3`.
Sources:
https://causalai.net/r86.pdf#page=3
https://causalai.net/r86.pdf#page=5
https://causalai.net/r86.pdf#page=6
-/

namespace OpenCausalScience.Papers.JaberEtAl2022.PagCalculus

open Example3 (Mark closure)

@[expose] public section

/-- `mark u v` is the mark at `u` on the edge between `u` and `v`, with
`none` for nonadjacent vertices. -/
structure MarkedGraph (V : Type) where
  vertices : List V
  mark : V → V → Option Mark
  visible : V → V → Bool

namespace MarkedGraph

variable {V : Type} [BEq V] (g : MarkedGraph V)

def adjacent (u v : V) : Bool := (g.mark u v).isSome

def arrowAt (u v : V) : Bool := g.mark u v == some .arrow

def tailAt (u v : V) : Bool := g.mark u v == some .tail

def circleAt (u v : V) : Bool := g.mark u v == some .circle

/-- A directed edge from `u` to `v`. -/
def directed (u v : V) : Bool := g.tailAt u v && g.arrowAt v u

/-- The edge between `u` and `v` is out of a member of `xs`. -/
def outOfSet (xs : List V) (u v : V) : Bool :=
  (xs.contains u && g.directed u v) || (xs.contains v && g.directed v u)

/-- Delete the edges into members of `xs`. -/
def upper (xs : List V) : MarkedGraph V where
  vertices := g.vertices
  mark u v :=
    if (xs.contains u && g.arrowAt u v) || (xs.contains v && g.arrowAt v u) then none
    else g.mark u v
  visible := g.visible

/-- Delete the visible edges out of `xs` and make the invisible ones bidirected. -/
def lower (xs : List V) : MarkedGraph V where
  vertices := g.vertices
  mark u v :=
    if g.outOfSet xs u v then (if g.visible u v then none else some .arrow) else g.mark u v
  visible := g.visible

/-- The graph used by Rule 2 for actions `actions` and exchanged set `moved`. -/
def manipulate (actions moved : List V) : MarkedGraph V := (g.upper actions).lower moved

/-- The subgraph induced by `keep`. -/
def induced (keep : List V) : MarkedGraph V where
  vertices := g.vertices.filter keep.contains
  mark u v := if keep.contains u && keep.contains v then g.mark u v else none
  visible := g.visible

/-- Reflexive ancestors along directed edges. -/
def ancestorsOf (seeds : List V) : List V :=
  closure g.vertices (fun known u => g.directed u known) seeds.contains g.vertices.length

/-- An edge whose mark at `u` is a tail or a circle may begin a possibly
directed path from `u`. -/
def couldPointFrom (u v : V) : Bool := g.tailAt u v || g.circleAt u v

def possibleDescendants (seeds : List V) : List V :=
  closure g.vertices g.couldPointFrom seeds.contains g.vertices.length

def possibleAncestors (seeds : List V) : List V :=
  closure g.vertices (fun known u => g.couldPointFrom u known) seeds.contains
    g.vertices.length

/-- The circle-path closure of `seeds`. -/
def bucket (seeds : List V) : List V :=
  closure g.vertices (fun known u => g.circleAt known u && g.circleAt u known) seeds.contains
    g.vertices.length

def collider (a b c : V) : Bool := g.arrowAt b a && g.arrowAt b c

def definiteNoncollider (a b c : V) : Bool :=
  g.tailAt b a || g.tailAt b c || (g.circleAt b a && g.circleAt b c && !g.adjacent a c)

/-- The interior vertex `b` of the consecutive triple `a, b, c` is of definite
status and does not block the path. -/
def openTriple (conditioning ancestors : List V) (a b c : V) : Bool :=
  (g.collider a b c && ancestors.contains b) ||
    (g.definiteNoncollider a b c && !conditioning.contains b)

/-- Extend a proper simple path ending at `current`. The remaining fuel bounds
the number of vertices still to be added. -/
def connects (left right conditioning ancestors : List V) :
    Nat → Option V → V → List V → Bool
  | 0, _, _, _ => false
  | fuel + 1, previous, current, visited =>
    g.vertices.any fun next =>
      g.adjacent current next && !visited.contains next && !left.contains next &&
        (previous.map fun p => g.openTriple conditioning ancestors p current next).getD true &&
        (right.contains next ||
          connects left right conditioning ancestors fuel (some current) next (next :: visited))

/-- A definite m-connecting path joins `left` and `right` given `conditioning`. -/
def definitelyConnected (left right conditioning : List V) : Bool :=
  left.any fun x =>
    g.connects left right conditioning (g.ancestorsOf conditioning) g.vertices.length none x [x]

def mSeparated (left right conditioning : List V) : Bool :=
  !g.definitelyConnected left right conditioning

/-- Theorem 1, Rule 2: the antecedent for exchanging `moved` between actions and
observations, with the other actions `actions` and observations `evidence`. -/
def ruleTwoApplies (actions moved outcome evidence : List V) : Bool :=
  (g.manipulate actions moved).mSeparated moved outcome (actions ++ evidence)

/-- The path continues `a, b` with `rest`. Consecutive vertices are adjacent
and every interior vertex is open. -/
def openSteps (conditioning ancestors : List V) : V → V → List V → Bool
  | a, b, [] => g.adjacent a b
  | a, b, c :: rest =>
    g.adjacent a b && g.openTriple conditioning ancestors a b c &&
      openSteps conditioning ancestors b c rest

/-- The listed vertices are distinct and form a definite m-connecting path
given `conditioning`. -/
def definiteConnectingPath (conditioning path : List V) : Bool :=
  match path with
  | a :: b :: rest =>
    path.eraseDups.length == path.length &&
      g.openSteps conditioning (g.ancestorsOf conditioning) a b rest
  | _ => false

def invisibleEdge (u v : V) : Bool := g.adjacent u v && !g.visible u v

/-- Leave `source` along an invisible edge with an arrowhead at `source`. The
flag records whether the arrival edge has an arrowhead at the new vertex. -/
def advance (source target : V × Bool) : Bool :=
  source.2 && g.invisibleEdge source.1 target.1 && g.arrowAt source.1 target.1 &&
    (target.2 == g.arrowAt target.1 source.1)

/-- Definition 5, with the intermediate vertices of each path colliders. -/
def pcComponent (seeds : List V) : List V :=
  let states : List (V × Bool) := g.vertices.flatMap fun v => [(v, false), (v, true)]
  let initial (state : V × Bool) := seeds.any fun u =>
    g.invisibleEdge u state.1 && (state.2 == g.arrowAt state.1 u)
  let reached := closure states g.advance initial states.length
  g.vertices.filter fun v => seeds.contains v || reached.any fun state => state.1 == v

/-- Proposition 2's test for removing `bucket` from the vertices of `g`. -/
def admissible (bucket : List V) : Bool :=
  let descendants := g.possibleDescendants bucket
  (g.pcComponent bucket).all fun v => !descendants.contains v || bucket.contains v

/-- The conditioning variables of the denominator in Proposition 2. -/
def denominatorConditioning (bucket : List V) : List V :=
  let descendants := g.possibleDescendants bucket
  g.vertices.filter fun v => !descendants.contains v

end MarkedGraph

end

end OpenCausalScience.Papers.JaberEtAl2022.PagCalculus
