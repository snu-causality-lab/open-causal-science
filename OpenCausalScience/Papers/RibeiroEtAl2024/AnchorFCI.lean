module
public import OpenCausalScience.Graph.DirectedMixedGraph
public import OpenCausalScience.Graph.MixedSeparationExecutable
public import OpenCausalScience.Papers.SpirtesGlymour1991.OracleSkeleton

/-! The non-ancestral background condition, majority vote, and Figure 1(A)
of Ribeiro et al. (2024), §§2.4.1–2.4.2. This checks pre-orientation
graph operations and supplied adjacency pools with an exact m-separation
oracle. The paper's panels (C) and (D) report finite-sample runs.
https://doi.org/10.3389/fgene.2024.1436947 -/

namespace OpenCausalScience.Papers.RibeiroEtAl2024.AnchorFCI

@[expose] public section

open MixedGraph
open SpirtesGlymour1991.OracleSkeleton (subsets)

/-- In a directed/bidirected graph, a target that is not an ancestor of the
anchor has an arrowhead on their common edge. The
anchor endpoint can be a tail or an arrowhead. -/
theorem target_arrowhead_of_nonancestry {n : Nat} (G : MixedGraph n)
    {anchor target : Fin n} {atAnchor atTarget : Bool}
    (noLine : G.edge anchor false target false = false)
    (nonancestor : ¬ G.AncestorOf (· == anchor) target)
    (adjacent : G.edge anchor atAnchor target atTarget = true) : atTarget = true := by
  cases atTarget with
  | true => rfl
  | false =>
    cases atAnchor with
    | false => simp [noLine] at adjacent
    | true =>
      have backwards : G.edge target false anchor true = true :=
        (G.symmetric anchor true target false).symm.trans adjacent
      exact (nonancestor (.parent backwards (.conditioned (by simp)))).elim

/-- A prescribed arrowhead is at a target adjoining an anchor. Other
endpoints remain unresolved for the later orientation stage. -/
def prescribedArrowhead {n : Nat} (anchor : Fin n → Bool) (endpoint neighbor : Fin n) : Bool :=
  !anchor endpoint && anchor neighbor

/-- Conditional independence query restriction for the anchor pair search. -/
def conditioningAllowed {n : Nat} (anchor : Fin n → Bool) (x y : Fin n)
    (conditioning : List (Fin n)) : Bool :=
  !(anchor x && anchor y) || conditioning.all anchor

/-- A conditioning set contained in the ancestors of the two anchors is
admissible if every non-anchor is a non-ancestor of both anchors. -/
theorem ancestral_conditioning_allowed {n : Nat} (G : MixedGraph n)
    (anchor : Fin n → Bool) (x y : Fin n) (conditioning : List (Fin n))
    (included : ∀ v ∈ conditioning, G.AncestorOf (fun z => z == x || z == y) v)
    (nonancestor : ∀ v, anchor v = false →
      ¬ G.AncestorOf (fun z => z == x || z == y) v) :
    conditioningAllowed anchor x y conditioning = true := by
  have allAnchors : conditioning.all anchor = true := by
    apply List.all_eq_true.mpr
    intro v member
    cases mark : anchor v with
    | false => exact (nonancestor v mark (included v member)).elim
    | true => rfl
  simp [conditioningAllowed, allAnchors]

inductive TripleVote
  | collider
  | noncollider
  | ambiguous
  deriving DecidableEq, BEq, Repr

/-- Each vote records whether the middle belongs to one separating set.
A strict majority decides. Equal counts including zero leave the triple
ambiguous in the CGA graph stage. -/
def majority (inside outside : Nat) : TripleVote :=
  if inside < outside then .collider
  else if outside < inside then .noncollider
  else .ambiguous

theorem majority_equivalences (inside outside : Nat) :
    (majority inside outside = .collider ↔ inside < outside) ∧
    (majority inside outside = .noncollider ↔ outside < inside) ∧
    (majority inside outside = .ambiguous ↔ inside = outside) := by
  rcases Nat.lt_trichotomy inside outside with less | same | greater
  · have other : ¬outside < inside := by omega
    have different : inside ≠ outside := by omega
    simp [majority, less, other, different]
  · subst outside
    simp [majority]
  · have other : ¬inside < outside := by omega
    have different : inside ≠ outside := by omega
    simp [majority, greater, other, different]

/-- The fallback in pcalg's checkTriple with version.unf = c(1,1)
inserts a single negative vote when there are no accepted sets. -/
def pcalgMajority (inside outside : Nat) : TripleVote :=
  if inside == 0 && outside == 0 then .collider else majority inside outside

theorem no_votes_contrast :
    majority 0 0 = .ambiguous ∧ pcalgMajority 0 0 = .collider := by decide

def adjacent {n : Nat} (G : MixedGraph n) (u v : Fin n) : Bool :=
  G.edge u false v true || G.edge u true v false || G.edge u true v true

def separates {n : Nat} (G : MixedGraph n) (x y : Fin n)
    (conditioning : List (Fin n)) : Bool :=
  G.mSeparated (· == x) (· == y) conditioning.contains

/-- Search each endpoint's adjacency pool of a supplied directed/bidirected
skeleton separately. A set in both pools occurs twice in the result. -/
def acceptedSets {n : Nat} (G : MixedGraph n) (x y : Fin n) : List (List (Fin n)) :=
  let neighbors := fun v => (List.finRange n).filter (adjacent G v)
  (subsets (neighbors x) ++ subsets (neighbors y)).filter (separates G x y)

def voteCounts {n : Nat} (sets : List (List (Fin n))) (middle : Fin n) : Nat × Nat :=
  (sets.countP (·.contains middle), sets.countP (! ·.contains middle))

def tripleVote {n : Nat} (G : MixedGraph n) (x middle y : Fin n) : Nat × Nat × TripleVote :=
  let (inside, outside) := voteCounts (acceptedSets G x y).eraseDups middle
  (inside, outside, majority inside outside)

namespace Figure1

abbrev G1 : Fin 8 := 0
abbrev G2 : Fin 8 := 1
abbrev G3 : Fin 8 := 2
abbrev A : Fin 8 := 3
abbrev B : Fin 8 := 4
abbrev C : Fin 8 := 5
abbrev D : Fin 8 := 6
abbrev E : Fin 8 := 7

def anchors : List (Fin 8) := [G1, G2, G3]

def targets : List (Fin 8) := [A, B, C, D, E]

def arrows : List (Fin 8 × Fin 8) := [(G1, A), (G2, D), (G3, B), (A, C), (B, C)]

def bidirected : List (Fin 8 × Fin 8) := [(B, D), (B, E), (C, E)]

def mag : MixedGraph 8 := ofArcs arrows bidirected

def triples : List (Fin 8 × Fin 8 × Fin 8) := [(G1, A, C), (G2, D, B), (G3, B, C)]

def crossPairs : List (Fin 8 × Fin 8) :=
  (anchors.flatMap fun a => targets.map fun t => (a, t)).filter fun (a, t) => adjacent mag a t

theorem cross_edges_and_nonancestry :
    crossPairs = [(G1, A), (G2, D), (G3, B)] ∧
    (mag.ancestorVertices anchors.contains).all anchors.contains = true := by cbv

/-- Exact-oracle votes on the three unshielded triples named in §2.4.2.
Each count pair lists sets containing the middle and sets omitting it. -/
theorem exact_oracle_votes :
    triples.all (fun (x, m, y) =>
      adjacent mag x m && adjacent mag m y && !(adjacent mag x y)) = true ∧
    triples.map (fun (x, m, y) => tripleVote mag x m y) =
      [(4, 0, .noncollider), (0, 8, .collider), (2, 0, .noncollider)] := by cbv

theorem exact_oracle_anchor_pairs :
    crossPairs.all (fun (a, t) => !(separates mag a t [])) = true ∧
    (anchors.flatMap fun a => anchors.filterMap fun b =>
      if a < b then some (a, b) else none).all (fun (a, b) => separates mag a b []) = true := by
  cbv

end Figure1

def repeatedSeparatorVotes : List (List (Fin 3)) := [[], [0, 1], [], [0, 2]]

/-- If the empty separator appears in both endpoint pools while each of
two separators containing the center appears once, occurrence voting
ties and distinct-set voting favors a noncollider. -/
theorem repeated_separator_contrast :
    let (inside, outside) := voteCounts repeatedSeparatorVotes 0
    let (distinctInside, distinctOutside) := voteCounts repeatedSeparatorVotes.eraseDups 0
    majority inside outside = .ambiguous ∧ majority distinctInside distinctOutside = .noncollider := by
  decide

end
end OpenCausalScience.Papers.RibeiroEtAl2024.AnchorFCI
