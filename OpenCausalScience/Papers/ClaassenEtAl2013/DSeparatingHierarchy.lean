module
public import OpenCausalScience.Graph.DirectedMixedGraph
public import OpenCausalScience.Graph.MSeparation
public import OpenCausalScience.Graph.MixedSeparation

/-! Claassen, Mooij and Heskes (UAI 2013), Definition 5 and Figure 4(b).
https://proceedings.mlr.press/r11/claassen13a.html -/

namespace OpenCausalScience.Papers.ClaassenEtAl2013.DSeparatingHierarchy

open MarkedGraph

@[expose] public section

variable {V : Type}

/-- Definition 5, as the closure of the seed under the separators
recorded for pairs of vertices already in the hierarchy. -/
inductive InHierarchy (records : V → V → List V → Prop) (seed : V → Prop) : V → Prop
  | initial {v} : seed v → InHierarchy records seed v
  | fromSeparator {x y v : V} {separator : List V} :
      x ≠ y → InHierarchy records seed x → InHierarchy records seed y →
      records x y separator → v ∈ separator → InHierarchy records seed v

def ClosedUnderSeparators (records : V → V → List V → Prop) (vertices : V → Prop) : Prop :=
  ∀ x y separator, x ≠ y → vertices x → vertices y →
    records x y separator → ∀ v ∈ separator, vertices v

theorem hierarchy_is_closed (records : V → V → List V → Prop) (seed : V → Prop) :
    ClosedUnderSeparators records (InHierarchy records seed) := by
  intro x y separator distinct fromX fromY recorded v member
  exact .fromSeparator distinct fromX fromY recorded member

theorem hierarchy_is_least (records : V → V → List V → Prop) (seed vertices : V → Prop)
    (containsSeed : ∀ v, seed v → vertices v) (closed : ClosedUnderSeparators records vertices) :
    ∀ v, InHierarchy records seed v → vertices v := by
  intro v included
  induction included with
  | initial start => exact containsSeed _ start
  | fromSeparator distinct _ _ recorded member left right =>
    exact closed _ _ _ distinct left right recorded _ member

/-- Retaining old separation records and seeds cannot remove a vertex
from a D-separating hierarchy. -/
theorem hierarchy_mono {records other : V → V → List V → Prop} {seed larger : V → Prop}
    (containsSeed : ∀ v, seed v → larger v)
    (containsRecords : ∀ x y separator, records x y separator → other x y separator) :
    ∀ v, InHierarchy records seed v → InHierarchy other larger v := by
  apply hierarchy_is_least records seed
  · intro v present
    exact .initial (containsSeed v present)
  · intro x y separator distinct left right recorded v present
    exact .fromSeparator distinct left right (containsRecords x y separator recorded) present

/-- An edge of the underlying graph survives every exact separator test.
This applies to both adjacency search and the hierarchy-based refinement. -/
theorem deleted_pair_is_nonadjacent {n : Nat} {G : MarkedGraph n} {x y : Fin n}
    (distinct : x ≠ y) {conditioned : BitVec n} (separator : G.MSeparated x y conditioned) :
    G.adjacent x y = false := by
  cases knows : G.adjacent x y with
  | false => rfl
  | true => exact (separator (G.adjacent_mConnected distinct knows conditioned)).elim

/-- The ancestry argument after recorded minimal separators are known
to contain only ancestors of their endpoints or of selection variables. -/
theorem hierarchy_ancestry (records : V → V → List V → Prop) (seed selection : V → Prop)
    (ancestor : V → V → Prop)
    (refl : ∀ v, ancestor v v)
    (trans : ∀ p q r, ancestor p q → ancestor q r → ancestor p r)
    (separatorAncestors : ∀ x y separator, x ≠ y → records x y separator →
      ∀ v ∈ separator, ancestor v x ∨ ancestor v y ∨ (∃ s, selection s ∧ ancestor v s)) :
    ∀ v, InHierarchy records seed v → ∃ start, (seed start ∨ selection start) ∧ ancestor v start := by
  apply hierarchy_is_least records seed
    (fun v => ∃ start, (seed start ∨ selection start) ∧ ancestor v start)
  · exact fun v hv => ⟨v, Or.inl hv, refl v⟩
  · intro x y separator distinct ⟨left, hleft, aleft⟩ ⟨right, hright, aright⟩ recorded v member
    rcases separatorAncestors x y separator distinct recorded v member with vx | vy | ⟨s, hs, vs⟩
    · exact ⟨left, hleft, trans v x left vx aleft⟩
    · exact ⟨right, hright, trans v y right vy aright⟩
    · exact ⟨s, Or.inr hs, vs⟩

namespace Figure4B

abbrev x : Fin 5 := 0
abbrev y : Fin 5 := 1
abbrev u : Fin 5 := 2
abbrev v : Fin 5 := 3
abbrev z : Fin 5 := 4

def graph : MarkedGraph 5 := ofAscending fun left right =>
  match left.val, right.val with
  | 0, 2 | 1, 3 => some (true, true)
  | 0, 3 | 1, 2 | 2, 4 | 3, 4 => some (true, false)
  | _, _ => none

def separator : BitVec 5 := BitVec.ofNat 5 28

set_option maxRecDepth 4096 in
theorem uvz_separates : graph.MSeparated x y separator :=
  (graph.mConnected_false_iff x y separator).1 (by decide +kernel)

theorem z_not_adjacent_to_endpoints :
    graph.adjacent x z = false ∧ graph.adjacent y z = false := by decide +kernel

/-- The two short noncollider paths force U and V. Once both are conditioned
on, the path through Z forces Z as well. -/
theorem every_separator_contains_uvz (cond : BitVec 5)
    (separates : graph.MSeparated x y cond) :
    conditioned cond u = true ∧ conditioned cond v = true ∧ conditioned cond z = true := by
  have hu := graph.noncollider_in_separator (b := u) (x := x) (y := y)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) separates
  have hv := graph.noncollider_in_separator (b := v) (x := x) (y := y)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) separates
  refine ⟨hu, hv, ?_⟩
  cases hz : conditioned cond z with
  | true => rfl
  | false =>
    exfalso
    apply separates
    refine ⟨[x, u, z, v, y], by decide, rfl, rfl, ?_⟩
    change (true && (if true then graph.activated cond u else !conditioned cond u) &&
      (true && (if false then graph.activated cond z else !conditioned cond z) &&
        (true && (if true then graph.activated cond v else !conditioned cond v) && true))) = true
    simp [graph.activated_of_conditioned cond u hu, graph.activated_of_conditioned cond v hv, hz]

/-- The initial `U,V` separation supplies the nonadjacent vertex to
Definition 5's hierarchy. -/
theorem z_in_neighbor_hierarchy {records : Fin 5 → Fin 5 → List (Fin 5) → Prop}
    (known : records u v [z]) :
    InHierarchy records (fun q => q = x ∨ q = y ∨ q = u ∨ q = v) z := by
  exact .fromSeparator (by decide) (.initial (.inr (.inr (.inl rfl))))
    (.initial (.inr (.inr (.inr rfl)))) known (by simp)

set_option maxRecDepth 4096 in
/-- The displayed MAG's CI witnesses for the two arrowheads at the
spurious `X–Y` link in the augmented skeleton (Definition 3). -/
theorem augmentation_witnesses :
    graph.MSeparated x z (BitVec.ofNat 5 8) ∧
    graph.MConnected x z (BitVec.ofNat 5 10) ∧
    graph.MSeparated y z (BitVec.ofNat 5 4) ∧
    graph.MConnected y z (BitVec.ofNat 5 5) ∧
    graph.MSeparated u v (BitVec.ofNat 5 16) := by
  exact ⟨(graph.mConnected_false_iff _ _ _).mp (by decide +kernel),
    (graph.mConnected_iff _ _ _).mp (by decide +kernel),
    (graph.mConnected_false_iff _ _ _).mp (by decide +kernel),
    (graph.mConnected_iff _ _ _).mp (by decide +kernel),
    (graph.mConnected_false_iff _ _ _).mp (by decide +kernel)⟩

end Figure4B

namespace Figure5A

abbrev x : Fin 8 := 0
abbrev y : Fin 8 := 1
abbrev s : Fin 8 := 2
abbrev t : Fin 8 := 3
abbrev u : Fin 8 := 4
abbrev v : Fin 8 := 5
abbrev w : Fin 8 := 6
abbrev z : Fin 8 := 7

/-- The graph as drawn in Figure 5(a), including `X ← V ↔ Z`. -/
def graph : MixedGraph 8 := MixedGraph.ofArcs
  [(w, s), (w, t), (s, z), (t, x), (z, u), (v, x), (u, y)]
  [(s, x), (t, z), (z, v), (x, u), (v, y)]

def printedXZ : Fin 8 → Bool := MixedGraph.vertices [s, t, w]
def correctedXZ : Fin 8 → Bool := MixedGraph.vertices [s, t, v, w]
def printedXY : Fin 8 → Bool := MixedGraph.vertices [s, t, u, v, w, z]

/-- The caption's `X,Z` set leaves `X ← V ↔ Z` open. The interior
vertex `V` is an unconditioned noncollider. -/
theorem printed_xz_open_path : graph.PathConnected (· == x) (· == z) printedXZ := by
  have turn : graph.Step printedXZ (v, false) (z, true) := by
    refine ⟨true, rfl, ?_⟩
    change printedXZ v = false
    rfl
  exact ⟨x, true, (v, false), [z], (z, true), rfl, rfl,
    .cons turn (.nil _), rfl, by decide⟩

set_option maxRecDepth 16384 in
/-- Adding `V` separates `X,Z`. The caption's separate `X,Y` set
already separates its own endpoints. -/
theorem corrected_and_printed_separate :
    graph.mSeparated (· == x) (· == z) correctedXZ = true ∧
    graph.mSeparated (· == x) (· == y) printedXY = true := by
  exact ⟨by cbv, by cbv⟩

set_option maxRecDepth 16384 in
/-- Removing any one of the four vertices from the corrected `X,Z` set
leaves an active path. -/
theorem corrected_xz_single_deletions :
    ([s, t, v, w] : List (Fin 8)).all (fun remove =>
      !(graph.mSeparated (· == x) (· == z) (fun q => correctedXZ q && q != remove))) = true := by
  cbv

end Figure5A
end
end OpenCausalScience.Papers.ClaassenEtAl2013.DSeparatingHierarchy
