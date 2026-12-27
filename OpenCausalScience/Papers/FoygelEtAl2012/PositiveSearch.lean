module
public import OpenCausalScience.Papers.FoygelEtAl2012.MaxFlow

/-! # Positive half-trek search

Foygel, Draisma and Drton (2012), [§6.1, Theorems 6–7 and Algorithm 1]
(https://arxiv.org/pdf/1107.5552v2#page=17). The per-vertex network is represented
by the paths of the shared network whose left node comes from the allowed set and
whose right nodes are in the target's copy of the graph. We prove its criterion
for parent-covering unit paths and the corresponding ordering argument.
-/

namespace OpenCausalScience.Papers.FoygelEtAl2012.PositiveSearch

open OpenCausalScience
open OpenCausalScience.Papers.FoygelEtAl2012.HalfTrekCriterion
open OpenCausalScience.Papers.FoygelEtAl2012.MaxFlow

@[expose] public section

variable {m : Nat}

/-- A path in the per-vertex network from an allowed left node to the parent `k`.
With fixed `v`, `L{v, y}` represents `L(y)` and `R_v(u)` represents `R(u)`. -/
def PositivePath (G : MixedGraph m) (v : Fin m) (allowed : Fin m → Prop)
    (k : Fin m) (path : List (FlowNode m)) : Prop :=
  FlowPath G path ∧
    (∃ y, allowed y ∧ path.head? = some (pairNode v y)) ∧
    path.getLast? = some (.right v k)

/-- Unit paths saturating each edge from a parent into the sink, indexed by its parent. -/
structure PositiveFlow (G : MixedGraph m) (v : Fin m) (allowed : Fin m → Prop) where
  path : Fin m → List (FlowNode m)
  valid : ∀ k, Directed G k v → PositivePath G v allowed k (path k)
  disjoint : ∀ k k', Directed G k v → Directed G k' v → k ≠ k' →
    ∀ node, node ∈ path k → node ∉ path k'

theorem positive_path_iff {G : MixedGraph m} {v k : Fin m} {allowed : Fin m → Prop}
    {path : List (FlowNode m)} :
    PositivePath G v allowed k path ↔
      ∃ y right, path = encodePath v y right ∧ allowed y ∧ y ≠ v ∧
        ¬ Bidirected G y v ∧ HalfTrek G y k right ∧ Directed G k v := by
  constructor
  · rintro ⟨walk, ⟨a, member, head⟩, last⟩
    obtain ⟨target, y, parent, right, rfl, different, notSibling, trek, incoming⟩ :=
      flowPath_decode walk
    rw [encodePath_getLast trek] at last
    simp only [Option.some.injEq, FlowNode.right.injEq] at last
    obtain ⟨rfl, rfl⟩ := last
    have key : pairNode target y = pairNode target a := by simpa [encodePath] using head
    obtain ⟨_, rfl⟩ | ⟨_, bad⟩ := pairNode_eq key
    · exact ⟨y, right, rfl, member, different, notSibling, trek, incoming⟩
    · exact (different bad).elim
  · rintro ⟨y, right, rfl, member, different, notSibling, trek, incoming⟩
    exact ⟨encodePath_flowPath different notSibling trek incoming,
      ⟨y, member, rfl⟩, encodePath_getLast trek⟩

private theorem pairNode_not_right {v y u : Fin m} :
    pairNode v y ≠ .right v u := by
  unfold pairNode
  split <;> intro bad <;> cases bad

/-- Theorem 6 in integral path form. The saturated network is equivalent to a
half-trek system whose sources all lie in the allowed set. -/
theorem positive_flow_iff {G : MixedGraph m} {v : Fin m} {allowed : Fin m → Prop} :
    Nonempty (PositiveFlow G v allowed) ↔
      ∃ Y, SatisfiesHTC G v Y ∧ ∀ y, Y y → allowed y := by
  constructor
  · rintro ⟨flow⟩
    classical
    have representatives : ∀ k : Fin m, ∃ p : Fin m × List (Fin m), Directed G k v →
        flow.path k = encodePath v p.1 p.2 ∧ allowed p.1 ∧
          p.1 ≠ v ∧ ¬ Bidirected G p.1 v ∧ HalfTrek G p.1 k p.2 := by
      intro k
      by_cases incoming : Directed G k v
      · obtain ⟨y, right, path, member, different, notSibling, trek, _⟩ :=
          positive_path_iff.mp (flow.valid k incoming)
        exact ⟨(y, right), fun _ => ⟨path, member, different, notSibling, trek⟩⟩
      · exact ⟨(k, []), fun impossible => (incoming impossible).elim⟩
    let rep : Fin m → Fin m × List (Fin m) := fun k => Classical.choose (representatives k)
    have facts (k : Fin m) (incoming : Directed G k v) :=
      Classical.choose_spec (representatives k) incoming
    let Y (y : Fin m) : Prop := ∃ k, Directed G k v ∧ (rep k).1 = y
    refine ⟨Y, ⟨?_, ⟨{
      source := fun k => (rep k).1
      right := fun k => (rep k).2
      halfTrek := fun k incoming => (facts k incoming).2.2.2.2
      sources_distinct := ?_
      rights_disjoint := ?_
      image := fun _ => Iff.rfl }⟩⟩, ?_⟩
    · rintro y ⟨k, incoming, rfl⟩
      exact ⟨(facts k incoming).2.2.1, (facts k incoming).2.2.2.1⟩
    · intro k k' incoming incoming' equal
      apply Classical.byContradiction
      intro different
      apply flow.disjoint k k' incoming incoming' different (pairNode v (rep k).1)
      · rw [(facts k incoming).1]
        exact mem_encodePath.mpr (.inl rfl)
      · rw [(facts k' incoming').1, equal]
        exact mem_encodePath.mpr (.inl rfl)
    · intro k k' incoming incoming' different node member member'
      apply flow.disjoint k k' incoming incoming' different (.right v node)
      · rw [(facts k incoming).1]
        exact mem_encodePath.mpr (.inr ⟨node, member, rfl⟩)
      · rw [(facts k' incoming').1]
        exact mem_encodePath.mpr (.inr ⟨node, member', rfl⟩)
    · rintro y ⟨k, incoming, rfl⟩
      exact (facts k incoming).2.1
  · rintro ⟨Y, ⟨outside, ⟨system⟩⟩, allowedSource⟩
    have source_mem (k : Fin m) (incoming : Directed G k v) : Y (system.source k) :=
      (system.image _).mpr ⟨k, incoming, rfl⟩
    refine ⟨{
      path := fun k => encodePath v (system.source k) (system.right k)
      valid := ?_
      disjoint := ?_ }⟩
    · intro k incoming
      obtain ⟨different, notSibling⟩ := outside _ (source_mem k incoming)
      exact positive_path_iff.mpr ⟨system.source k, system.right k, rfl,
        allowedSource _ (source_mem k incoming), different, notSibling,
        system.halfTrek k incoming, incoming⟩
    · intro k k' incoming incoming' different node member member'
      rcases mem_encodePath.mp member with left | ⟨u, hu, rfl⟩ <;>
        rcases mem_encodePath.mp member' with left' | ⟨u', hu', right'⟩
      · obtain ⟨_, equal⟩ | ⟨_, impossible⟩ := pairNode_eq (left.symm.trans left')
        · exact different (system.sources_distinct k k' incoming incoming' equal)
        · exact (outside _ (source_mem k incoming)).1 impossible
      · exact pairNode_not_right (left.symm.trans right')
      · exact pairNode_not_right left'.symm
      · cases right'
        exact system.rights_disjoint k k' incoming incoming' different u hu hu'

/-- Algorithm 1's candidate set at a given solved prefix. -/
def Allowed (G : MixedGraph m) (solved : Fin m → Prop) (v w : Fin m) : Prop :=
  w ≠ v ∧ ¬ Bidirected G w v ∧ (solved w ∨ ¬ InHtr G v w)

/-- The search can add `v` if its per-vertex network reaches all parents. -/
def CanSolve (G : MixedGraph m) (solved : Fin m → Prop) (v : Fin m) : Prop :=
  Nonempty (PositiveFlow G v (Allowed G solved v))

theorem can_solve_of_parentless {G : MixedGraph m} {solved : Fin m → Prop} {v : Fin m}
    (parentless : ∀ k, ¬ Directed G k v) : CanSolve G solved v :=
  ⟨{
    path := fun _ => []
    valid := fun k incoming => (parentless k incoming).elim
    disjoint := fun k _ incoming => (parentless k incoming).elim }⟩

/-- A local witness at each rank of a completed search supplies the order and families
required by Theorem 1's graphical condition. -/
theorem htc_of_complete_search {G : MixedGraph m} (rank : Fin m → Nat)
    (complete : ∀ v, CanSolve G (fun w => rank w < rank v) v) :
    HTCIdentifiable G := by
  classical
  have found : ∀ v, ∃ Y, SatisfiesHTC G v Y ∧
      ∀ y, Y y → Allowed G (fun w => rank w < rank v) v y :=
    fun v => positive_flow_iff.mp (complete v)
  let Y v := Classical.choose (found v)
  refine ⟨Y, rank, fun v => (Classical.choose_spec (found v)).1, ?_⟩
  intro v y member htr
  rcases ((Classical.choose_spec (found v)).2 y member).2.2 with earlier | outside
  · exact earlier
  · exact (outside htr).elim

/-- If the search stalls with an unsolved vertex, there cannot be a complete half-trek
order: taking the earliest unsolved vertex in such an order gives an allowed flow. -/
theorem not_htc_of_stalled_search {G : MixedGraph m} (solved : Fin m → Prop)
    (unfinished : ∃ v, ¬ solved v)
    (stalled : ∀ v, ¬ solved v → ¬ CanSolve G solved v) :
    ¬ HTCIdentifiable G := by
  classical
  apply not_identifiable_of_cover (fun v => ¬ solved v) unfinished
  intro v unsolved Y htc
  apply Classical.byContradiction
  intro none
  apply stalled v unsolved
  apply positive_flow_iff.mpr
  refine ⟨Y, htc, fun y member => ⟨(htc.1 y member).1, (htc.1 y member).2, ?_⟩⟩
  by_cases htr : InHtr G v y
  · exact .inl (Classical.byContradiction fun no => none ⟨y, member, no, htr⟩)
  · exact .inr htr

/-- The instrumental-variable graph of Example 1 with `1 → 2 → 3` and `2 ↔ 3`.
Using zero-based labels, the allowed instrument 0 reaches parent 1 via a directed
half-trek into the sink for vertex 2. -/
def instrumentalGraph : MixedGraph 3 :=
  MixedGraph.ofArcs [(0, 1), (1, 2)] [(1, 2)]

theorem instrument_outcome_positive_flow : Nonempty (PositiveFlow instrumentalGraph 2 (· = 0)) := by
  apply positive_flow_iff.mpr
  have system : SystemWitness instrumentalGraph 2 (fun w => w == 0)
      (fun _ => 0) (fun _ => [0, 1]) := by decide
  exact ⟨fun w => (w == 0) = true, satisfiesHTC_of_witness system,
    fun _ member => beq_iff_eq.mp member⟩

end
end OpenCausalScience.Papers.FoygelEtAl2012.PositiveSearch
