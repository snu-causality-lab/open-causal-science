module
public import OpenCausalScience.Graph.MixedSeparationExecutable
public import OpenCausalScience.Papers.TianPearl2003.IdentifyRecurrence
public import OpenCausalScience.Papers.JaberEtAl2022.PagCalculus

/-! # Figure 4(b–c): the failed conditional query and its reduced joint

Jaber, Ribeiro, Zhang and Bareinboim, R-86 (May 2022), Observation 3,
Figure 4 and Algorithm 2. The query is `P_x(y | z)` on the PAG `P₂` of
Figure 4(b). The bucket `{X, Z}` meets `D = PossAn(Y ∪ Z)` and is not
contained in it. Line 4's Rule 2 test fails because `X ←◦ W → Y` is a
definite m-connecting path given `Z` after the X-lower-manipulation. CIDP
returns FAIL at line 7.

The source then cites the causal diagram `G` of Figure 4(c) and
Shpitser–Pearl (2006), Corollary 2. In `G` the path `Z ← W → Y` blocks the
Rule 2 exchange of `Z`, so IDC reduces the query to the exact joint
`P_x(y, z)`. Tian's recursion for the factor on `Z` stops at the ancestor
fixed point `{X, Z}`. The vertex sets `{X, Z}` and `{Z}` satisfy the
conditions of a hedge for this joint. Two structural models compatible with
`G` have the same strictly positive observational distribution and different
values of both `P_x(y, z)` and `P_x(y | z)`.
Source: https://causalai.net/r86.pdf#page=8
-/

namespace OpenCausalScience.Papers.JaberEtAl2022.Figure4C

open Example3 (Mark)
open PagCalculus
open TianPearl2003.IdentifyRecurrence

@[expose] public section

inductive Vertex
  | w | t | x | z | y
  deriving DecidableEq, BEq

def vertices : List Vertex := [.w, .t, .x, .z, .y]

/-- One entry per edge of Figure 4(b). -/
def edge : Vertex → Vertex → Option (Mark × Mark)
  | .w, .x | .w, .z | .t, .x | .t, .z => some (.circle, .arrow)
  | .x, .z => some (.circle, .circle)
  | .w, .y | .z, .y => some (.tail, .arrow)
  | _, _ => none

def markAt (u v : Vertex) : Option Mark :=
  (edge u v).map Prod.fst <|> (edge v u).map Prod.snd

/-- The edge labelled `v` in the drawing. -/
def visible (u v : Vertex) : Bool :=
  match u, v with
  | .z, .y | .y, .z => true
  | _, _ => false

def pag : MarkedGraph Vertex := ⟨vertices, markAt, visible⟩

/-- `T ◦→ Z` is into the tail of `Z → Y` and `T` is not adjacent to `Y`. No
edge is into `W`, so `W → Y` is invisible. -/
theorem visibility_labels :
    (pag.arrowAt .z .t && !pag.adjacent .t .y) = true ∧
      vertices.all (fun v => !pag.arrowAt .w v) = true := by
  decide +kernel

/-- Lines 1–7 for `P_x(y | z)`. No edge is out of `X`, so the manipulation
leaves `P₂` unchanged and the path `X ←◦ W → Y` stays open given `Z`. -/
theorem cidp_fails_at_line_seven :
    (pag.induced [.w, .t, .z, .y]).possibleAncestors [.y, .z] = [.w, .t, .z, .y] ∧
      pag.bucket [.x] = [.x, .z] ∧
      vertices.all (fun v => !pag.directed .x v) = true ∧
      (pag.manipulate [] [.x]).definiteConnectingPath [.z] [.x, .w, .y] = true ∧
      pag.ruleTwoApplies [] [.x] [.y] [.z] = false := by
  decide +kernel

/-- Appendix E, Proposition 6, Case (2b) chooses a next vertex beyond the
last vertex in the treatment bucket on a route to evidence. On `X ◦–◦ Z`
the only evidence endpoint is itself in that bucket. The failure path
from Figure 4(b) is into `X`. -/
theorem case_two_b_same_bucket_endpoint :
    pag.arrowAt .x .w = true ∧
      pag.bucket [.x] = [.x, .z] ∧
      pag.mark .x .z = some .circle ∧ pag.mark .z .x = some .circle := by
  decide +kernel

abbrev w : Fin 5 := 0
abbrev t : Fin 5 := 1
abbrev x : Fin 5 := 2
abbrev z : Fin 5 := 3
abbrev y : Fin 5 := 4

def observed : Vertices 5 := [w, t, x, z, y]

/-- The directed edges of `G` are W → X, W → Z, W → Y, T → X, T → Z, X → Z
and Z → Y, with X ↔ Z. -/
def markedEdge (u : Fin 5) (atU : Bool) (v : Fin 5) (atV : Bool) : Bool :=
  match u.val, v.val with
  | 2, 3 => atV
  | 3, 2 => atU
  | 0, 2 | 0, 3 | 0, 4 | 1, 2 | 1, 3 | 3, 4 => !atU && atV
  | 2, 0 | 3, 0 | 4, 0 | 2, 1 | 3, 1 | 4, 3 => atU && !atV
  | _, _ => false

def graph : MixedGraph 5 where
  edge := markedEdge
  symmetric := by decide +kernel
  loop_free := by decide +kernel
  no_arrow_of_undirected := by
    intro u v _ _ undirected
    have none : ∀ a b, markedEdge a false b false = false := by decide +kernel
    rw [none] at undirected
    contradiction

theorem directed_edges_increase :
    ∀ u v, graph.edge u false v true = true → u.val < v.val := by decide +kernel

/-- Delete the arrowheads into `X` and the tails at `Z`. `G` has no undirected
edge, so the second deletion removes the directed edges out of `Z`. -/
def cutEdge (u : Fin 5) (atU : Bool) (v : Fin 5) (atV : Bool) : Bool :=
  !(u == x && atU) && !(v == x && atV) && !(u == z && !atU) && !(v == z && !atV) &&
    graph.edge u atU v atV

/-- The graph of IDC's Rule 2 test for moving `Z` into the actions. -/
def ruleTwoGraph : MixedGraph 5 where
  edge := cutEdge
  symmetric := by decide +kernel
  loop_free := by decide +kernel
  no_arrow_of_undirected := by
    intro u v _ _ undirected
    have none : ∀ a b, cutEdge a false b false = false := by decide +kernel
    rw [none] at undirected
    contradiction

/-- The walk `Z ← W → Y` with `X` conditioned on. -/
theorem rule_two_blocked : ruleTwoGraph.mSeparated (· == z) (· == y) (· == x) = false := by
  apply Bool.eq_false_iff.mpr
  intro separated
  apply (ruleTwoGraph.m_separated_iff_no_walk _ _ _).mp separated
  exact ⟨(w, false), (y, true), ⟨z, true, rfl, rfl⟩, .extend (.refl _) ⟨false, rfl, rfl⟩, rfl⟩

def cComponents (current : Vertices 5) : List (Vertices 5) :=
  (current.map (district graph current)).eraseDups

def factorPlan (current : Vertices 5) (root : Fin 5) : List (Instruction 5) :=
  identifyPlan graph (district graph current root) root (district graph observed root)

/-- The joint `P_x(y, z)` needs every observed vertex. Without `X` each
vertex is its own c-component, and Tian's recursion for the factor on `Z`
reaches the ancestor fixed point `{X, Z}`. -/
theorem reduced_joint_trace :
    ancestors graph observed [y, z] = observed ∧
      cComponents [w, t, z, y] = [[w], [t], [z], [y]] ∧
      cComponents observed = [[w], [t], [x, z], [y]] ∧
      factorPlan [w, t, z, y] z = [.ancestorFixedPoint [x, z]] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  unfold factorPlan
  rw [identifyPlan]
  decide +kernel

/-- The members of `current` without a child in `current`. -/
def roots (current : Vertices 5) : Vertices 5 :=
  current.filter fun u => !current.any (graph.edge u false · true)

def atMostOneChild (current : Vertices 5) : Bool :=
  current.all fun u => (current.filter (graph.edge u false · true)).length ≤ 1

/-- `{X, Z}` and `{Z}` are bidirected-connected, each vertex has at most one
child inside, and both have the root set `{Z}` in `Y ∪ Z`. The larger set
meets `X` and the smaller one does not. -/
theorem hedge_for_reduced_joint :
    district graph [x, z] z = [x, z] ∧ district graph [z] z = [z] ∧
      atMostOneChild [x, z] = true ∧ atMostOneChild [z] = true ∧
      roots [x, z] = [z] ∧ roots [z] = [z] ∧ [x, z].contains x = true ∧
      [z].contains x = false := by
  decide +kernel

/-- Fair roots `W`, `T` and a fair latent shared by `X` and `Z`. The private
noises of `Z` and `Y` take the value `true` with probability `1/4`. -/
structure Noise where
  w : Bool
  t : Bool
  shared : Bool
  z : Bool
  y : Bool

def atoms : List Noise :=
  [false, true].flatMap fun w =>
    [false, true].flatMap fun t =>
      [false, true].flatMap fun shared =>
        [false, true].flatMap fun z =>
          [false, true].map fun y => ⟨w, t, shared, z, y⟩

def privateMass (bit : Bool) : Rat := if bit then 1/4 else 3/4

def mass (event : Noise → Bool) : Rat :=
  (atoms.map fun atom => if event atom then 1/8 * privateMass atom.z * privateMass atom.y
    else 0).sum

/-- `X` reads the shared latent. -/
def xValue (atom : Noise) : Bool := atom.shared

/-- The first model reads the shared latent and `W`. The second reads the
parents `X` and `W`. -/
def zValue (second : Bool) (x : Bool) (atom : Noise) : Bool :=
  Bool.xor (Bool.xor (if second then x else atom.shared) atom.w) atom.z

/-- `Y` reads its parent `W`. -/
def yValue (atom : Noise) : Bool := Bool.xor atom.w atom.y

def observedMass (second w t x z y : Bool) : Rat :=
  mass fun atom => (atom.w == w) && (atom.t == t) && (xValue atom == x) &&
    (zValue second (xValue atom) atom == z) && (yValue atom == y)

/-- The reduced joint `P_x(y, z)`. -/
def reducedJoint (second x z y : Bool) : Rat :=
  mass fun atom => (zValue second x atom == z) && (yValue atom == y)

/-- The conditional effect `P_x(y | z)`. -/
def conditionalEffect (second x z y : Bool) : Rat :=
  reducedJoint second x z y / (reducedJoint second x z false + reducedJoint second x z true)

theorem noise_normalized : mass (fun _ => true) = 1 := by decide +kernel

theorem positive_observational_agreement (w t x z y : Bool) :
    0 < observedMass false w t x z y ∧
      observedMass false w t x z y = observedMass true w t x z y := by
  cases w <;> cases t <;> cases x <;> cases z <;> cases y <;> decide +kernel

theorem reduced_joint_disagrees :
    reducedJoint false false false true = 1/4 ∧ reducedJoint true false false true = 3/16 := by
  decide +kernel

theorem conditional_effect_disagrees :
    conditionalEffect false false false true = 1/2 ∧
      conditionalEffect true false false true = 3/8 := by
  decide +kernel

end

end OpenCausalScience.Papers.JaberEtAl2022.Figure4C
