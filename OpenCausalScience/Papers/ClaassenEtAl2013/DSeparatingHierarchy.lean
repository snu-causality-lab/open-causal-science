module
public import OpenCausalScience.Graph.MSeparation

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

end Figure4B
end
end OpenCausalScience.Papers.ClaassenEtAl2013.DSeparatingHierarchy
