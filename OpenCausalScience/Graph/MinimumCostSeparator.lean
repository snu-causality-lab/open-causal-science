module
public import OpenCausalScience.Graph.MixedSeparatorChecks

/-! # Minimum-cost separators and directed cuts

The in/out copies of a removable vertex are joined by its finite-cost
arc. Every other arc receives a capacity larger than the total removable
cost. See van der Zander, Liśkiewicz and Textor (2019), https://arxiv.org/abs/1803.00116.
-/

namespace OpenCausalScience.SeparatorBoundary.MinimumCost

@[expose] public section

variable {n : Nat}

inductive SplitVertex (n : Nat)
  | source
  | sink
  | input (v : Fin n)
  | output (v : Fin n)

def hardArc (edge : Fin n → Fin n → Prop) (left right removable : Fin n → Prop) :
    SplitVertex n → SplitVertex n → Prop
  | .source, .input v => left v
  | .input u, .output v => u = v ∧ ¬ removable u
  | .output u, .input v => edge u v
  | .output v, .sink => right v
  | _, _ => False

def RespectsHard (edge : Fin n → Fin n → Prop) (left right removable : Fin n → Prop)
    (side : SplitVertex n → Prop) : Prop :=
  ∀ a b, hardArc edge left right removable a b → side a → side b

def Chooses (side : SplitVertex n → Prop) (v : Fin n) : Prop :=
  side (.input v) ∧ ¬ side (.output v)

def IsSplitCut (edge : Fin n → Fin n → Prop) (left right removable : Fin n → Prop)
    (side : SplitVertex n → Prop) : Prop :=
  side .source ∧ ¬ side .sink ∧ RespectsHard edge left right removable side

/-- Every partition cutting only removable split arcs yields a separator. -/
theorem split_cut_separates {edge : Fin n → Fin n → Prop} {left right removable : Fin n → Prop}
    {side : SplitVertex n → Prop} (cut : IsSplitCut edge left right removable side)
    (rightOutside : ∀ v, right v → ¬ removable v) :
    (∀ v, Chooses side v → removable v) ∧ Separated edge left right (Chooses side) := by
  classical
  obtain ⟨source, sink, respects⟩ := cut
  have eligible (v) (chosen : Chooses side v) : removable v := by
    apply Classical.byContradiction
    intro forbidden
    exact chosen.2 (respects (.input v) (.output v) ⟨rfl, forbidden⟩ chosen.1)
  have reaches_input {v} (path : Reach edge left (Chooses side) v) : side (.input v) := by
    induction path with
    | seed starts => exact respects .source _ starts source
    | step _ openVertex next ih =>
      exact respects (.output _) (.input _) next (by
        apply Classical.byContradiction
        intro closed
        exact openVertex ⟨ih, closed⟩)
  refine ⟨eligible, fun v terminal path => sink ?_⟩
  apply respects (.output v) .sink terminal
  apply Classical.byContradiction
  intro outside
  exact rightOutside v terminal (eligible v ⟨reaches_input path, outside⟩)

/-- A separator gives a partition with exactly its selected split arcs.
The input copies of chosen vertices may be put on the source side even
when they are unreachable. Their output copies are on the sink side. -/
theorem exists_split_cut_for_separator {edge : Fin n → Fin n → Prop}
    {left right removable chosen : Fin n → Prop}
    (permitted : ∀ v, chosen v → removable v) (separates : Separated edge left right chosen) :
    ∃ side, IsSplitCut edge left right removable side ∧
      ∀ v, Chooses side v ↔ chosen v := by
  let side : SplitVertex n → Prop
    | .source => True
    | .sink => False
    | .input v => Reach edge left chosen v ∨ chosen v
    | .output v => Reach edge left chosen v ∧ ¬ chosen v
  refine ⟨side, ⟨trivial, id, ?_⟩, ?_⟩
  · intro a b arc inside
    cases a <;> cases b <;> try exact False.elim arc
    case source.input v =>
      exact .inl (.seed arc)
    case input.output u v =>
      change u = v ∧ ¬ removable u at arc
      obtain ⟨same, unavailable⟩ := arc
      subst v
      have openVertex : ¬ chosen u := fun h => unavailable (permitted u h)
      exact ⟨inside.resolve_right openVertex, openVertex⟩
    case output.input u v =>
      exact .inl (.step inside.1 inside.2 arc)
    case output.sink v =>
      exact separates v arc inside.1
  · intro v
    change ((Reach edge left chosen v ∨ chosen v) ∧
      ¬ (Reach edge left chosen v ∧ ¬ chosen v)) ↔ chosen v
    classical
    constructor
    · rintro ⟨here, beyond⟩
      apply Classical.byContradiction
      intro omitted
      exact beyond ⟨here.resolve_right omitted, omitted⟩
    · intro selected
      exact ⟨.inr selected, fun h => h.2 selected⟩

def allSplitVertices (n : Nat) : List (SplitVertex n) :=
  [.source, .sink] ++ (List.finRange n).map .input ++ (List.finRange n).map .output

private theorem mem_all_split_vertices (v : SplitVertex n) : v ∈ allSplitVertices n := by
  cases v <;> simp [allSplitVertices, List.mem_finRange]

noncomputable def cost (weight : Fin n → Nat) (chosen : Fin n → Prop) : Nat :=
  open Classical in
  ((List.finRange n).map fun v => if chosen v then weight v else 0).sum

def finiteInfinity (weight : Fin n → Nat) : Nat :=
  ((List.finRange n).map weight).sum + 1

noncomputable def hardCrossings (edge : Fin n → Fin n → Prop)
    (left right removable : Fin n → Prop) (side : SplitVertex n → Prop) : Nat := by
  classical
  exact ((allSplitVertices n).flatMap fun a => (allSplitVertices n).map fun b => (a, b)).countP
    fun (a, b) => decide (hardArc edge left right removable a b ∧ side a ∧ ¬ side b)

noncomputable def cutCapacity (edge : Fin n → Fin n → Prop)
    (left right removable : Fin n → Prop) (weight : Fin n → Nat) (side : SplitVertex n → Prop) : Nat :=
  hardCrossings edge left right removable side * finiteInfinity weight +
    cost weight (fun v => removable v ∧ Chooses side v)

private theorem no_hard_crossings_iff {edge : Fin n → Fin n → Prop}
    {left right removable : Fin n → Prop} {side : SplitVertex n → Prop} :
    hardCrossings edge left right removable side = 0 ↔ RespectsHard edge left right removable side := by
  classical
  unfold hardCrossings
  rw [List.countP_eq_zero]
  constructor
  · intro avoids a b arc start
    have present : (a, b) ∈ (allSplitVertices n).flatMap
        (fun a => (allSplitVertices n).map fun b => (a, b)) :=
      List.mem_flatMap.mpr ⟨a, mem_all_split_vertices a,
        List.mem_map.mpr ⟨b, mem_all_split_vertices b, rfl⟩⟩
    apply Classical.byContradiction
    intro finish
    have impossible := avoids (a, b) present
    simp [arc, start, finish] at impossible
  · intro respects pair _
    obtain ⟨a, b⟩ := pair
    intro crossing
    have h := of_decide_eq_true crossing
    exact h.2.2 (respects a b h.1 h.2.1)

private theorem cost_le_total (weight : Fin n → Nat) (chosen : Fin n → Prop) :
    cost weight chosen ≤ ((List.finRange n).map weight).sum := by
  classical
  unfold cost
  generalize List.finRange n = vertices
  induction vertices with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (by split <;> simp) ih

theorem cost_mono (weight : Fin n → Nat) {small large : Fin n → Prop}
    (subset : ∀ v, small v → large v) : cost weight small ≤ cost weight large := by
  classical
  unfold cost
  generalize List.finRange n = vertices
  induction vertices with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (by by_cases h : small v <;> simp [h, subset v]) ih

theorem cost_union (weight : Fin n → Nat) {first second : Fin n → Prop}
    (disjoint : ∀ v, first v → ¬ second v) :
    cost weight (fun v => first v ∨ second v) = cost weight first + cost weight second := by
  classical
  unfold cost
  generalize List.finRange n = vertices
  induction vertices with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases hf : first v
    · simp [hf, disjoint v hf, Nat.add_assoc]
    · by_cases hs : second v <;> simp [hf, hs, Nat.add_left_comm]

/-- The capacity threshold characterizes the exclusion of every hard arc
from the cut. The remaining cost is exactly the sum of the decoded vertices. -/
theorem cut_capacity_lt_infinity_iff {edge : Fin n → Fin n → Prop}
    {left right removable : Fin n → Prop} {side : SplitVertex n → Prop} (weight : Fin n → Nat) :
    cutCapacity edge left right removable weight side < finiteInfinity weight ↔
      RespectsHard edge left right removable side := by
  rw [← no_hard_crossings_iff]
  unfold cutCapacity
  constructor
  · intro finite
    apply Classical.byContradiction
    intro crosses
    have count := Nat.pos_of_ne_zero crosses
    have lower := Nat.mul_le_mul_right (finiteInfinity weight) count
    simp only [Nat.one_mul] at lower
    exact (Nat.not_lt_of_ge (Nat.le_trans lower (Nat.le_add_right _ _))) finite
  · intro noCrossing
    rw [noCrossing, Nat.zero_mul, Nat.zero_add]
    exact Nat.lt_succ_of_le (cost_le_total weight _)

theorem cut_capacity_eq_cost {edge : Fin n → Fin n → Prop}
    {left right removable : Fin n → Prop} {side : SplitVertex n → Prop}
    (weight : Fin n → Nat) (respects : RespectsHard edge left right removable side) :
    cutCapacity edge left right removable weight side = cost weight (Chooses side) := by
  have eligible (v) : removable v ∧ Chooses side v ↔ Chooses side v :=
    ⟨And.right, fun chosen => ⟨Classical.byContradiction fun forbidden =>
      chosen.2 (respects (.input v) (.output v) ⟨rfl, forbidden⟩ chosen.1), chosen⟩⟩
  unfold cutCapacity
  rw [no_hard_crossings_iff.mpr respects, Nat.zero_mul, Nat.zero_add]
  congr
  funext v
  exact propext (eligible v)

/-- The minimum-cost vertex problem has the same objective values as
cuts below finite infinity. A cut solver may use any tie-breaking rule. -/
theorem feasible_cut_cost_iff {edge : Fin n → Fin n → Prop}
    {left right removable : Fin n → Prop} (weight : Fin n → Nat) (value : Nat)
    (rightOutside : ∀ v, right v → ¬ removable v) :
    (∃ side, side .source ∧ ¬ side .sink ∧
      cutCapacity edge left right removable weight side < finiteInfinity weight ∧
      cutCapacity edge left right removable weight side = value) ↔
    (∃ chosen, (∀ v, chosen v → removable v) ∧ Separated edge left right chosen ∧
      cost weight chosen = value) := by
  constructor
  · rintro ⟨side, source, sink, finite, costEq⟩
    have proper := (cut_capacity_lt_infinity_iff weight).mp finite
    obtain ⟨permitted, separates⟩ := split_cut_separates ⟨source, sink, proper⟩ rightOutside
    exact ⟨Chooses side, permitted, separates, (cut_capacity_eq_cost weight proper).symm.trans costEq⟩
  · rintro ⟨chosen, permitted, separates, costEq⟩
    obtain ⟨side, ⟨source, sink, proper⟩, extracts⟩ := exists_split_cut_for_separator permitted separates
    have same : Chooses side = chosen := funext fun v => propext (extracts v)
    refine ⟨side, source, sink, (cut_capacity_lt_infinity_iff weight).mpr proper, ?_⟩
    rw [cut_capacity_eq_cost weight proper, same, costEq]

end
end OpenCausalScience.SeparatorBoundary.MinimumCost

namespace OpenCausalScience.MixedGraph.MinimumCost

open OpenCausalScience.SeparatorBoundary (Separated)
open OpenCausalScience.SeparatorBoundary.MinimumCost

@[expose] public section

variable {n : Nat}

def withoutRequired (edge : Fin n → Fin n → Prop) (required : Fin n → Prop)
    (u v : Fin n) : Prop :=
  edge u v ∧ ¬ required u ∧ ¬ required v

private theorem separated_without_required_iff {edge : Fin n → Fin n → Prop}
    {left right required optional : Fin n → Prop}
    (rightOutside : ∀ v, right v → ¬ required v) :
    Separated (withoutRequired edge required) left right optional ↔
      Separated edge left right (fun v => required v ∨ optional v) := by
  have forward {v : Fin n}
      (reaches : SeparatorBoundary.Reach edge left (fun v => required v ∨ optional v) v) :
      ¬ required v → SeparatorBoundary.Reach (withoutRequired edge required) left optional v := by
    induction reaches with
    | seed fromLeft => exact fun _ => .seed fromLeft
    | step _ opened next ih =>
      intro current
      have previous := fun h => opened (.inl h)
      exact .step (ih previous) (fun h => opened (.inr h)) ⟨next, previous, current⟩
  have backward {v : Fin n}
      (reaches : SeparatorBoundary.Reach (withoutRequired edge required) left optional v) :
      SeparatorBoundary.Reach edge left (fun v => required v ∨ optional v) v := by
    induction reaches with
    | seed fromLeft => exact .seed fromLeft
    | step _ opened next ih => exact .step ih (fun h => h.elim next.2.1 opened) next.1
  exact ⟨fun sep v hy h => sep v hy (forward h (rightOutside v hy)),
    fun sep v hy h => sep v hy (backward h)⟩

def cutAdjacency (G : MixedGraph n) (X Y I : Fin n → Bool) (u v : Fin n) : Prop :=
  withoutRequired (fun a b => G.colliderAugmented (G.queryAnterior X Y I) a b = true)
    (fun a => I a = true) u v

def removable (G : MixedGraph n) (X Y I R : Fin n → Bool) (v : Fin n) : Prop :=
  R v = true ∧ G.queryAnterior X Y I v = true ∧ I v ≠ true

/-- Optimize weights over all legal m-separators, including those with
vertices outside the fixed anterior set. Removing such vertices preserves
separation and cannot increase the cost. The required part contributes a
fixed offset to the objective in the residual cut network. -/
theorem m_separator_cost_at_most_iff_split_cut (G : MixedGraph n)
    (X Y I R : Fin n → Bool) (weight : Fin n → Nat) (bound : Nat)
    (disjoint : ∀ v, X v = true → Y v = false)
    (requiredAllowed : ∀ v, I v = true → R v = true)
    (allowedLeft : ∀ v, R v = true → X v = false)
    (allowedRight : ∀ v, R v = true → Y v = false) :
    (∃ Z, G.IsMSeparator X Y I R Z ∧ cost weight (fun v => Z v = true) ≤ bound) ↔
    ∃ side, side .source ∧ ¬ side .sink ∧
      cutCapacity (cutAdjacency G X Y I) (fun v => X v = true) (fun v => Y v = true)
        (removable G X Y I R) weight side < finiteInfinity weight ∧
      cost weight (fun v => I v = true) +
        cutCapacity (cutAdjacency G X Y I) (fun v => X v = true) (fun v => Y v = true)
          (removable G X Y I R) weight side ≤ bound := by
  let A := G.queryAnterior X Y I
  let adj : Fin n → Fin n → Prop := fun u v => G.colliderAugmented A u v = true
  let residual := cutAdjacency G X Y I
  let eligible := removable G X Y I R
  have leftOutside {Z : Fin n → Bool} (within : ∀ v, Z v = true → R v = true)
      (v : Fin n) (h : X v = true) : Z v = false :=
    Bool.eq_false_iff.mpr fun chosen => Bool.eq_false_iff.mp (allowedLeft v (within v chosen)) h
  have rightOutside {Z : Fin n → Bool} (within : ∀ v, Z v = true → R v = true)
      (v : Fin n) (h : Y v = true) : Z v = false :=
    Bool.eq_false_iff.mpr fun chosen => Bool.eq_false_iff.mp (allowedRight v (within v chosen)) h
  have residual_iff (optional : Fin n → Prop) :
      Separated residual (fun v => X v = true) (fun v => Y v = true) optional ↔
        Separated adj (fun v => X v = true) (fun v => Y v = true)
          (fun v => I v = true ∨ optional v) :=
    separated_without_required_iff (fun v hy hi => Bool.eq_false_iff.mp
      (rightOutside requiredAllowed v hy) hi)
  have cuts (value : Nat) := feasible_cut_cost_iff (edge := residual)
    (left := fun v => X v = true) (right := fun v => Y v = true)
    (removable := eligible) weight value
    (fun v hy he => Bool.eq_false_iff.mp (allowedRight v he.1) hy)
  constructor
  · rintro ⟨Z, legal, withinBudget⟩
    let W : Fin n → Bool := fun v => Z v && A v
    have clamped : G.IsMSeparator X Y I R W :=
      clamp_m_separator disjoint (leftOutside legal.2.1) (rightOutside legal.2.1) legal
    have inAnterior (v) (selected : W v = true) : A v = true :=
      (Bool.and_eq_true_iff.mp selected).2
    let optional : Fin n → Prop := fun v => W v = true ∧ I v ≠ true
    have describes (v) : (I v = true ∨ optional v) ↔ W v = true :=
      ⟨fun h => h.elim (clamped.1 v) And.left,
        fun hw => if h : I v = true then .inl h else .inr ⟨hw, h⟩⟩
    have same : (fun v => I v = true ∨ optional v) = (fun v => W v = true) :=
      funext fun v => propext (describes v)
    have sep : Separated adj (fun v => X v = true) (fun v => Y v = true) (fun v => W v = true) :=
      (no_walkConnected_iff_fixed_augmentation disjoint (leftOutside clamped.2.1)
        (rightOutside clamped.2.1) clamped.1 inAnterior).mp clamped.2.2
    have resSep := (residual_iff optional).mpr (same.symm ▸ sep)
    have permitted (v) (selected : optional v) : eligible v :=
      ⟨clamped.2.1 v selected.1, inAnterior v selected.1, selected.2⟩
    obtain ⟨side, source, sink, proper, capacity⟩ :=
      (cuts (cost weight optional)).mpr ⟨optional, permitted, resSep, rfl⟩
    refine ⟨side, source, sink, proper, ?_⟩
    rw [capacity, ← cost_union weight (fun v hi ho => ho.2 hi), same]
    exact Nat.le_trans
      (cost_mono weight (fun _ h => (Bool.and_eq_true_iff.mp h).1)) withinBudget
  · rintro ⟨side, source, sink, proper, withinBudget⟩
    obtain ⟨optional, permitted, sep, capacity⟩ :=
      (cuts _).mp ⟨side, source, sink, proper, rfl⟩
    classical
    let Z : Fin n → Bool := fun v => decide (I v = true ∨ optional v)
    have describes (v) : Z v = true ↔ (I v = true ∨ optional v) := decide_eq_true_iff
    have same : (fun v => Z v = true) = (fun v => I v = true ∨ optional v) :=
      funext fun v => propext (describes v)
    have includes (v) (hi : I v = true) : Z v = true := (describes v).mpr (.inl hi)
    have within (v) (hz : Z v = true) : R v = true :=
      ((describes v).mp hz).elim (requiredAllowed v) (fun h => (permitted v h).1)
    have anterior (v) (hz : Z v = true) : A v = true :=
      ((describes v).mp hz).elim relevant_condition (fun h => (permitted v h).2.1)
    refine ⟨Z, ⟨includes, within, ?_⟩, ?_⟩
    · exact (no_walkConnected_iff_fixed_augmentation disjoint (leftOutside within)
        (rightOutside within) includes anterior).mpr (same.symm ▸ (residual_iff optional).mp sep)
    · rw [same, cost_union weight (fun v hi ho => (permitted v ho).2.2 hi), capacity]
      exact withinBudget

end
end OpenCausalScience.MixedGraph.MinimumCost
