module
public import OpenCausalScience.Papers.FoygelEtAl2012.MaxFlow

/-! # The graphs of Figure 2 and Figure 4

[Foygel, Draisma and Drton (2012)](https://arxiv.org/abs/1107.5552), arXiv:1107.5552v2.
Example 5 ([pp. 10–11](https://arxiv.org/pdf/1107.5552v2#page=10)) shows that the graph of
Figure 2 ([p. 8](https://arxiv.org/pdf/1107.5552v2#page=8)) is HTC-identifiable. Example 7
([p. 14](https://arxiv.org/pdf/1107.5552v2#page=14)) states that the graphs (a) and (c) of
Figure 4 ([p. 15](https://arxiv.org/pdf/1107.5552v2#page=15)) are HTC-infinite-to-one and the
graphs (b) and (d) are HTC-inconclusive. Example 7 also states that all four graphs are
generically infinite-to-one; that algebraic claim is not formalized.

Node `k` of a figure is `vk`, the element `k - 1` of `Fin 5`. Every graph-level fact is
checked by `decide` on explicit half-treks, families and cuts, and transferred by the
general theorems of `HalfTrekCriterion` and `MaxFlow`. For each graph of Figure 4 the flow
test of Theorem 8 is checked as well: `G_flow` has no `|D|` disjoint paths for (a) and (c)
and has them for (b) and (d).
-/

namespace OpenCausalScience.Papers.FoygelEtAl2012.Examples

open OpenCausalScience
open OpenCausalScience.Papers.FoygelEtAl2012.HalfTrekCriterion
open OpenCausalScience.Papers.FoygelEtAl2012.MaxFlow

@[expose] public section

abbrev v1 : Fin 5 := 0
abbrev v2 : Fin 5 := 1
abbrev v3 : Fin 5 := 2
abbrev v4 : Fin 5 := 3
abbrev v5 : Fin 5 := 4

/-! ## Figure 2 and Example 5 -/

namespace Figure2

/-- `1 → 2 → 3 → 4 → 5` with `1 ↔ 2`, `3 ↔ 4`, `1 ↔ 4`, `4 ↔ 5` and `1 ↔ 5`. -/
def graph : MixedGraph 5 :=
  MixedGraph.ofArcs [(v1, v2), (v2, v3), (v3, v4), (v4, v5)]
    [(v1, v2), (v3, v4), (v1, v4), (v4, v5), (v1, v5)]

/-- `Y₁ = ∅`, `Y₂ = {5}`, `Y₃ = {2}`, `Y₄ = {2}`, `Y₅ = {3}`. -/
def family (v : Fin 5) : List (Fin 5) :=
  if v = v2 then [v5] else if v = v3 then [v2] else if v = v4 then [v2]
  else if v = v5 then [v3] else []

/-- Each node other than `1` has one parent; this is the source of its half-trek. -/
def source (v _k : Fin 5) : Fin 5 :=
  if v = v2 then v5 else if v = v3 then v2 else if v = v4 then v2 else v3

/-- Right sides of `5 ↔ 1`, `2`, `2 → 3` and `3 → 4`, into the parents `1`, `2`, `3`, `4`
of `2`, `3`, `4`, `5`. -/
def right (v _k : Fin 5) : List (Fin 5) :=
  if v = v2 then [v1] else if v = v3 then [v2] else if v = v4 then [v2, v3] else [v3, v4]

/-- The order `1 ≺ 3 ≺ 5 ≺ 2 ≺ 4`. -/
def rank (v : Fin 5) : Nat :=
  if v = v1 then 0 else if v = v3 then 1 else if v = v5 then 2 else if v = v2 then 3 else 4

theorem systems :
    ∀ v, SystemWitness graph v (fun w => (family v).contains w) (source v) (right v) := by
  decide

/-- `2 ∉ htr(3)`: half-treks from `3` stay in `{3, 4, 5}`. -/
theorem two_not_in_htr_three : ¬ InHtr graph v3 v2 := by
  rintro ⟨-, -, _, trek⟩
  have inside := halfTrek_target (T := fun a => a = v3 ∨ a = v4 ∨ a = v5) (by decide)
    (.inl rfl) (by decide) trek
  exact absurd inside (by decide)

/-- Example 5: the graph of Figure 2 is HTC-identifiable. The only pair `w ∈ Y_v` against
the order is `2 ∈ Y₃`, and `2 ∉ htr(3)`. -/
theorem identifiable : HTCIdentifiable graph := by
  refine ⟨fun v w => (family v).contains w = true, rank,
    fun v => satisfiesHTC_of_witness (systems v), ?_⟩
  intro v w member htr
  by_cases lower : rank w < rank v
  · exact lower
  · have pair : v = v3 ∧ w = v2 := (by decide : ∀ v w : Fin 5,
      (family v).contains w = true → ¬ rank w < rank v → v = v3 ∧ w = v2) v w member lower
    obtain ⟨rfl, rfl⟩ := pair
    exact absurd htr two_not_in_htr_three

end Figure2

/-! ## Figure 4(a): HTC-infinite-to-one -/

namespace Figure4a

def graph : MixedGraph 5 :=
  MixedGraph.ofArcs
    [(v1, v2), (v1, v3), (v1, v4), (v1, v5), (v2, v3), (v2, v4), (v3, v4), (v3, v5)]
    [(v2, v3), (v2, v5)]

/-- Every set satisfying the half-trek criterion with respect to `3` contains `5`. The
parent `1` has no parent and no sibling, so its source is `1`. Half-treks into the parent
`2` start in `{1, 2}` or at a sibling `3` or `5` of `2`; of these, only `5` is neither `1`,
`3`, nor the sibling `2` of `3`. -/
theorem three_contains_five {Y : Fin 5 → Prop} (htc : SatisfiesHTC graph v3 Y) : Y v5 := by
  obtain ⟨outside, ⟨sys⟩⟩ := htc
  have first : Directed graph v1 v3 := by decide
  have second : Directed graph v2 v3 := by decide
  have top : sys.source v1 = v1 :=
    (by decide : ∀ s : Fin 5, (s = v1 ∨ ∃ z, z = v1 ∧ Bidirected graph s z) → s = v1) _
      (halfTrek_source (T := fun a => a = v1) (by decide) (sys.halfTrek v1 first) rfl)
  have member : Y (sys.source v2) := (sys.image _).mpr ⟨v2, second, rfl⟩
  obtain ⟨notSelf, notSibling⟩ := outside _ member
  have notTop : sys.source v2 ≠ v1 := fun same =>
    absurd (sys.sources_distinct v1 v2 first second (top.trans same.symm)) (by decide)
  have forced := (by decide : ∀ s : Fin 5,
      ((s = v1 ∨ s = v2) ∨ ∃ z, (z = v1 ∨ z = v2) ∧ Bidirected graph s z) →
        s ≠ v3 → ¬ Bidirected graph s v3 → s ≠ v1 → s = v5) _
    (halfTrek_source (T := fun a => a = v1 ∨ a = v2) (by decide) (sys.halfTrek v2 second)
      (.inr rfl)) notSelf notSibling notTop
  rw [← forced]
  exact member

/-- Every set satisfying the half-trek criterion with respect to `5` contains `3`: half-treks
into the parent `3` start in `{1, 2, 3}` or at a sibling `2` or `5`, and `1` is taken by
the parent `1`, `5` is the node itself, and `2` is a sibling of `5`. -/
theorem five_contains_three {Y : Fin 5 → Prop} (htc : SatisfiesHTC graph v5 Y) : Y v3 := by
  obtain ⟨outside, ⟨sys⟩⟩ := htc
  have first : Directed graph v1 v5 := by decide
  have third : Directed graph v3 v5 := by decide
  have top : sys.source v1 = v1 :=
    (by decide : ∀ s : Fin 5, (s = v1 ∨ ∃ z, z = v1 ∧ Bidirected graph s z) → s = v1) _
      (halfTrek_source (T := fun a => a = v1) (by decide) (sys.halfTrek v1 first) rfl)
  have member : Y (sys.source v3) := (sys.image _).mpr ⟨v3, third, rfl⟩
  obtain ⟨notSelf, notSibling⟩ := outside _ member
  have notTop : sys.source v3 ≠ v1 := fun same =>
    absurd (sys.sources_distinct v1 v3 first third (top.trans same.symm)) (by decide)
  have forced := (by decide : ∀ s : Fin 5,
      ((s = v1 ∨ s = v2 ∨ s = v3) ∨ ∃ z, (z = v1 ∨ z = v2 ∨ z = v3) ∧ Bidirected graph s z) →
        s ≠ v5 → ¬ Bidirected graph s v5 → s ≠ v1 → s = v3) _
    (halfTrek_source (T := fun a => a = v1 ∨ a = v2 ∨ a = v3) (by decide)
      (sys.halfTrek v3 third) (.inr (.inr rfl))) notSelf notSibling notTop
  rw [← forced]
  exact member

/-- Figure 4(a) is HTC-infinite-to-one: a family whose sets all satisfy the half-trek
criterion has `5 ∈ Y₃` and `3 ∈ Y₅`. -/
theorem infiniteToOne : HTCInfiniteToOne graph := by
  intro Y
  by_cases three : SatisfiesHTC graph v3 (Y v3)
  · by_cases five : SatisfiesHTC graph v5 (Y v5)
    · exact .inr ⟨v3, v5, five_contains_three five, three_contains_five three⟩
    · exact .inl ⟨v5, five⟩
  · exact .inl ⟨v3, three⟩

theorem edgeCount_eq : edgeCount graph = 8 := by decide

/-- Seven internal nodes of `G_flow` that meet every source-to-sink path. -/
def cut : List (FlowNode 5) :=
  [.right v2 v1, .right v3 v1, .right v4 v1, .right v4 v2, .right v4 v3, .right v5 v1,
    .left v3 v5]

/-- The nodes outside `cut` that are reachable from the source. -/
def reach : List (FlowNode 5) :=
  [.left v1 v2, .left v1 v3, .left v1 v4, .left v1 v5, .left v2 v4, .left v3 v4, .left v4 v5,
    .right v1 v2, .right v1 v3, .right v1 v4, .right v1 v5, .right v2 v4, .right v3 v4,
    .right v4 v5, .right v5 v4]

theorem cut_blocks : CutWitness graph cut reach := by decide

/-- The flow test of Theorem 8: every flow has size at most `7 < |D| = 8`. -/
theorem flow_le_seven {k : Nat} (flow : FlowOfSize graph k) : k ≤ 7 :=
  flow_le_of_cut cut (blocks_of_witness cut_blocks) flow

theorem no_flow : ¬ FlowOfSize graph (edgeCount graph) := fun flow => by
  have bound := flow_le_seven flow
  rw [edgeCount_eq] at bound
  exact absurd bound (by decide)

end Figure4a

/-! ## Figure 4(b): HTC-inconclusive -/

namespace Figure4b

def graph : MixedGraph 5 :=
  MixedGraph.ofArcs [(v1, v2), (v1, v3), (v1, v4), (v1, v5), (v2, v3), (v4, v5)]
    [(v1, v2), (v1, v3), (v1, v4), (v1, v5)]

/-- `Y₁ = ∅`, `Y₂ = {4}`, `Y₃ = {2, 5}`, `Y₄ = {3}`, `Y₅ = {2, 4}`. -/
def family (v : Fin 5) : List (Fin 5) :=
  if v = v2 then [v4] else if v = v3 then [v2, v5] else if v = v4 then [v3]
  else if v = v5 then [v2, v4] else []

/-- The parent `1` is reached by `y ↔ 1`, the parents `2` of `3` and `4` of `5` trivially. -/
def source (v k : Fin 5) : Fin 5 :=
  if v = v2 then v4 else if v = v3 then (if k = v1 then v5 else v2) else if v = v4 then v3
  else if k = v1 then v2 else v4

def right (_v k : Fin 5) : List (Fin 5) := [k]

theorem systems :
    ∀ v, SystemWitness graph v (fun w => (family v).contains w) (source v) (right v) := by
  decide

/-- The family refutes the condition of Theorem 2. -/
theorem not_infiniteToOne : ¬ HTCInfiniteToOne graph :=
  not_infiniteToOne_of_family (fun v w => (family v).contains w = true)
    (fun v => satisfiesHTC_of_witness (systems v)) (by decide)

/-- Half-treks `v ↔ 1 → w`. -/
def trek (_v w : Fin 5) : List (Fin 5) := [v1, w]

/-- For `v ≠ 1`, every node other than `v` and its siblings lies in `{2, 3, 4, 5} ∩ htr(v)`. -/
theorem cover : CoverWitness graph (fun v => v != v1) trek := by decide

/-- The condition of Theorem 1 fails: no node of `{2, 3, 4, 5}` can come first. -/
theorem not_identifiable : ¬ HTCIdentifiable graph :=
  not_identifiable_of_witness ⟨v2, by decide⟩ cover

theorem inconclusive : HTCInconclusive graph := ⟨not_identifiable, not_infiniteToOne⟩

theorem edgeCount_eq : edgeCount graph = 6 := by decide

/-- The flow test of Theorem 8 finds `|D| = 6` disjoint paths. -/
theorem flow : FlowOfSize graph (edgeCount graph) :=
  flow_of_family (fun v w => (family v).contains w = true)
    (fun v => satisfiesHTC_of_witness (systems v)) (by decide)

end Figure4b

/-! ## Figure 4(c): HTC-infinite-to-one -/

namespace Figure4c

def graph : MixedGraph 5 :=
  MixedGraph.ofArcs [(v2, v1), (v1, v2), (v4, v1), (v5, v1), (v1, v3), (v3, v1)] [(v1, v2)]

/-- The node `1` has the four parents `2, 3, 4, 5`, but only `3, 4, 5` are neither `1` nor a
sibling of `1`. -/
theorem no_set (Y : Fin 5 → Prop) : ¬ SatisfiesHTC graph v1 Y :=
  not_satisfiesHTC_of_parents [v2, v3, v4, v5] [v3, v4, v5] (by decide) (by decide)
    (by decide) (by decide)

theorem infiniteToOne : HTCInfiniteToOne graph := fun Y => .inl ⟨v1, no_set (Y v1)⟩

theorem edgeCount_eq : edgeCount graph = 6 := by decide

/-- Five internal nodes of `G_flow` that meet every source-to-sink path. -/
def cut : List (FlowNode 5) :=
  [.left v1 v3, .left v1 v4, .left v1 v5, .right v2 v1, .right v3 v1]

/-- The nodes outside `cut` that are reachable from the source. -/
def reach : List (FlowNode 5) :=
  [.left v2 v3, .left v2 v4, .left v2 v5, .left v3 v4, .left v3 v5, .left v4 v5,
    .right v2 v3, .right v2 v4, .right v2 v5, .right v3 v2, .right v3 v4, .right v3 v5,
    .right v4 v1, .right v4 v2, .right v4 v3, .right v4 v5,
    .right v5 v1, .right v5 v2, .right v5 v3, .right v5 v4]

theorem cut_blocks : CutWitness graph cut reach := by decide

/-- The flow test of Theorem 8: every flow has size at most `5 < |D| = 6`. -/
theorem flow_le_five {k : Nat} (flow : FlowOfSize graph k) : k ≤ 5 :=
  flow_le_of_cut cut (blocks_of_witness cut_blocks) flow

theorem no_flow : ¬ FlowOfSize graph (edgeCount graph) := fun flow => by
  have bound := flow_le_five flow
  rw [edgeCount_eq] at bound
  exact absurd bound (by decide)

end Figure4c

/-! ## Figure 4(d): HTC-inconclusive -/

namespace Figure4d

def graph : MixedGraph 5 :=
  MixedGraph.ofArcs
    [(v2, v3), (v3, v2), (v3, v1), (v3, v4), (v1, v5), (v1, v4), (v2, v5), (v5, v2), (v4, v5)]
    [(v4, v5)]

/-- `Y₁ = {2}`, `Y₂ = {3, 4}`, `Y₃ = {1}`, `Y₄ = {1, 3}`, `Y₅ = {1, 2, 3}`. -/
def family (v : Fin 5) : List (Fin 5) :=
  if v = v1 then [v2] else if v = v2 then [v3, v4] else if v = v3 then [v1]
  else if v = v4 then [v1, v3] else [v1, v2, v3]

def source (v k : Fin 5) : Fin 5 :=
  if v = v1 then v2 else if v = v2 then (if k = v3 then v3 else v4) else if v = v3 then v1
  else if v = v4 then k else if k = v4 then v3 else k

/-- Right sides of `2 → 3`; `3` and `4 → 5`; `1 → 5 → 2`; `1` and `3`; `1`, `2` and
`3 → 4`. -/
def right (v k : Fin 5) : List (Fin 5) :=
  if v = v1 then [v2, v3] else if v = v2 then (if k = v3 then [v3] else [v4, v5])
  else if v = v3 then [v1, v5, v2] else if v = v4 then [k] else if k = v4 then [v3, v4]
  else [k]

theorem systems :
    ∀ v, SystemWitness graph v (fun w => (family v).contains w) (source v) (right v) := by
  decide

/-- The family refutes the condition of Theorem 2. -/
theorem not_infiniteToOne : ¬ HTCInfiniteToOne graph :=
  not_infiniteToOne_of_family (fun v w => (family v).contains w = true)
    (fun v => satisfiesHTC_of_witness (systems v)) (by decide)

/-- The prefix of a list up to the first occurrence of `w`. -/
def upTo (w : Fin 5) : List (Fin 5) → List (Fin 5)
  | [] => []
  | a :: rest => if a = w then [a] else a :: upTo w rest

/-- The directed cycle `1 → 4 → 5 → 2 → 3 → 1`, twice. -/
def cycle : List (Fin 5) := [v1, v4, v5, v2, v3, v1, v4, v5, v2, v3]

/-- The directed path from `v` to `w` along the cycle. -/
def trek (v w : Fin 5) : List (Fin 5) := upTo w (cycle.dropWhile (· != v))

/-- Every node has a parent, and every node other than `v` is reached from `v` along the
cycle. -/
theorem cover : CoverWitness graph (fun _ => true) trek := by decide

/-- The condition of Theorem 1 fails: no node can come first. -/
theorem not_identifiable : ¬ HTCIdentifiable graph :=
  not_identifiable_of_witness ⟨v1, rfl⟩ cover

theorem inconclusive : HTCInconclusive graph := ⟨not_identifiable, not_infiniteToOne⟩

theorem edgeCount_eq : edgeCount graph = 9 := by decide

/-- The flow test of Theorem 8 finds `|D| = 9` disjoint paths. -/
theorem flow : FlowOfSize graph (edgeCount graph) :=
  flow_of_family (fun v w => (family v).contains w = true)
    (fun v => satisfiesHTC_of_witness (systems v)) (by decide)

end Figure4d

/-- Example 7: (a) and (c) are HTC-infinite-to-one, (b) and (d) are HTC-inconclusive. -/
theorem figure4_classes :
    HTCInfiniteToOne Figure4a.graph ∧ HTCInconclusive Figure4b.graph ∧
      HTCInfiniteToOne Figure4c.graph ∧ HTCInconclusive Figure4d.graph :=
  ⟨Figure4a.infiniteToOne, Figure4b.inconclusive, Figure4c.infiniteToOne,
    Figure4d.inconclusive⟩

/-- The flow test of Theorem 8 on Figure 4: below `|D|` for (a) and (c), equal to `|D|` for
(b) and (d). -/
theorem figure4_flows :
    ¬ FlowOfSize Figure4a.graph 8 ∧ FlowOfSize Figure4b.graph 6 ∧
      ¬ FlowOfSize Figure4c.graph 6 ∧ FlowOfSize Figure4d.graph 9 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Figure4a.edgeCount_eq]
    exact Figure4a.no_flow
  · rw [← Figure4b.edgeCount_eq]
    exact Figure4b.flow
  · rw [← Figure4c.edgeCount_eq]
    exact Figure4c.no_flow
  · rw [← Figure4d.edgeCount_eq]
    exact Figure4d.flow

end

end OpenCausalScience.Papers.FoygelEtAl2012.Examples
