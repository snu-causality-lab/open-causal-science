module
public import Std

/-! # Sparse graph-separating designs

Lindgren, Kocaoglu, Dimakis and Vishwanath (NeurIPS 2018), Definition 4,
Proposition 10, Algorithm 2 and Theorem 11.
https://proceedings.neurips.cc/paper/2018/hash/ba3e9b6a519cfddc560b5d53210df1bd-Abstract.html

The general results count targets and cover the support of a bounded-degree
graph. The finite fixture refutes the printed factor with all vertices in its
denominator. The n₊ bound below is a separate derivation.
-/

namespace OpenCausalScience.Papers.LindgrenEtAl2018.SparseDesign

@[expose] public section

variable {Vertex : Type}

/-- The adjacency lists contain the neighbours of each vertex. -/
def IsVertexCover (neighbors : Vertex → List Vertex) (cover : List Vertex) : Prop :=
  ∀ u v, v ∈ neighbors u → u ∈ cover ∨ v ∈ cover

def Separates (neighbors : Vertex → List Vertex) (targets : List (List Vertex)) : Prop :=
  ∀ u v, v ∈ neighbors u →
    ∃ target ∈ targets, (u ∈ target ∧ v ∉ target) ∨ (v ∈ target ∧ u ∉ target)

theorem union_is_cover {neighbors : Vertex → List Vertex} {targets : List (List Vertex)}
    (separates : Separates neighbors targets) : IsVertexCover neighbors targets.flatten := by
  intro u v edge
  obtain ⟨target, inTargets, left | right⟩ := separates u v edge
  · exact .inl (List.mem_flatten.mpr ⟨target, inTargets, left.1⟩)
  · exact .inr (List.mem_flatten.mpr ⟨target, inTargets, right.1⟩)

private theorem flatMap_length_le {A B : Type} (blocks : A → List B) (xs : List A)
    (bound : Nat) (size : ∀ x ∈ xs, (blocks x).length ≤ bound) :
    (xs.flatMap blocks).length ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := size x List.mem_cons_self
    have tail := ih (fun y hy => size y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    omega

/-- Proposition 10 in cross-multiplied form. A minimum cover has at most
the total vertex capacity of a sparse separating family. -/
theorem cover_size_le_target_capacity {neighbors : Vertex → List Vertex}
    {targets : List (List Vertex)} {tau k : Nat}
    (minimum : ∀ cover, IsVertexCover neighbors cover → tau ≤ cover.length)
    (separates : Separates neighbors targets)
    (sparse : ∀ target ∈ targets, target.length ≤ k) : tau ≤ targets.length * k := by
  exact Nat.le_trans (minimum _ (union_is_cover separates))
    (by simpa using flatMap_length_le id targets k sparse)

/-- Splitting a proper coloring of a vertex cover into independent
blocks yields a graph-separating design. -/
theorem separates_of_independent_cover_blocks
    {neighbors : Vertex → List Vertex} {cover : List Vertex} {targets : List (List Vertex)}
    (covers : IsVertexCover neighbors cover) (containsCover : cover ⊆ targets.flatten)
    (independent : ∀ target ∈ targets, ∀ u ∈ target, ∀ v ∈ neighbors u, v ∉ target) :
    Separates neighbors targets := by
  intro u v edge
  rcases covers u v edge with left | right
  · obtain ⟨target, member, hasU⟩ := List.mem_flatten.mp (containsCover left)
    exact ⟨target, member, .inl ⟨hasU, independent target member u hasU v edge⟩⟩
  · obtain ⟨target, member, hasV⟩ := List.mem_flatten.mp (containsCover right)
    exact ⟨target, member, .inr ⟨hasV, fun hasU => independent target member u hasU v edge hasV⟩⟩

/-- Each nonisolated vertex is in the cover or is a neighbour of one
of its members. Overlapping closed neighbourhoods only increase the sum. -/
theorem support_size_le_closed_neighborhoods
    {neighbors : Vertex → List Vertex} {support cover : List Vertex} {delta : Nat}
    (distinct : support.Nodup)
    (nonisolated : ∀ u ∈ support, ∃ v, v ∈ neighbors u)
    (symmetric : ∀ u v, v ∈ neighbors u → u ∈ neighbors v)
    (covers : IsVertexCover neighbors cover)
    (degree : ∀ v ∈ cover, (neighbors v).length ≤ delta) :
    support.length ≤ cover.length * (delta + 1) := by
  let closed := fun v => v :: neighbors v
  have contained : support ⊆ cover.flatMap closed := by
    intro u hu
    obtain ⟨v, adjacent⟩ := nonisolated u hu
    apply List.mem_flatMap.mpr
    rcases covers u v adjacent with h | h
    · exact ⟨u, h, List.mem_cons_self⟩
    · exact ⟨v, h, List.mem_cons_of_mem _ (symmetric u v adjacent)⟩
  exact Nat.le_trans (distinct.length_le_of_subset contained)
    (flatMap_length_le closed cover (delta + 1) (fun v hv =>
      Nat.succ_le_succ (degree v hv)))

/-- The number of nonempty blocks when a class of size `size` is split
into full blocks of size `k` and one remainder if needed. -/
def chunks (k size : Nat) : Nat :=
  if size = 0 then 0 else 1 + (size - 1) / k

def blockCount (k : Nat) (sizes : List Nat) : Nat := (sizes.map (chunks k)).sum

private theorem sum_div_le {k : Nat} (positive : 0 < k) (sizes : List Nat) :
    (sizes.map (fun size => size / k)).sum ≤ sizes.sum / k := by
  apply (Nat.le_div_iff_mul_le positive).mpr
  induction sizes with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    have first := Nat.div_mul_le_self s k
    omega

private theorem sum_after_subtracting_one (sizes : List Nat)
    (positive : ∀ s ∈ sizes, 0 < s) :
    (sizes.map (fun size => size - 1)).sum + sizes.length = sizes.sum := by
  induction sizes with
  | nil => simp
  | cons s ss ih =>
    have hs := positive s List.mem_cons_self
    have equation := ih (fun r hr => positive r (List.mem_cons_of_mem _ hr))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem count_from_nonempty_classes (k : Nat) (sizes : List Nat)
    (positive : ∀ s ∈ sizes, 0 < s) :
    blockCount k sizes = sizes.length + (sizes.map (fun s => (s - 1) / k)).sum := by
  induction sizes with
  | nil => simp [blockCount]
  | cons s ss ih =>
    have hs := positive s List.mem_cons_self
    have tail := ih (fun r hr => positive r (List.mem_cons_of_mem _ hr))
    simp only [blockCount, List.map_cons, List.sum_cons, List.length_cons] at tail ⊢
    simp only [chunks, Nat.ne_of_gt hs, ite_false]
    omega

/-- With `tau` vertices in `chi` nonempty color classes, this gives
`chi + floor ((tau - chi) / k)`. -/
theorem block_count_le_floor {k : Nat} (positiveK : 0 < k) (sizes : List Nat)
    (positiveSizes : ∀ s ∈ sizes, 0 < s) :
    blockCount k sizes ≤ sizes.length + (sizes.sum - sizes.length) / k := by
  rw [count_from_nonempty_classes k sizes positiveSizes]
  have sumPred : (sizes.map (fun size => size - 1)).sum = sizes.sum - sizes.length := by
    have equation := sum_after_subtracting_one sizes positiveSizes
    omega
  have bound := sum_div_le positiveK (sizes.map (fun size => size - 1))
  rw [List.map_map, sumPred] at bound
  exact Nat.add_le_add_left bound _

theorem floor_bound_attained (k extra chiMinusOne : Nat) :
    let sizes := (extra + 1) :: List.replicate chiMinusOne 1
    blockCount k sizes = sizes.length + (sizes.sum - sizes.length) / k := by
  change blockCount k ((extra + 1) :: List.replicate chiMinusOne 1) = _
  have replicated : (List.replicate chiMinusOne (1 : Nat)).sum = chiMinusOne := by
    induction chiMinusOne with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih, Nat.add_comm]
  simp only [blockCount, List.map_cons, List.map_replicate, List.sum_cons,
    List.length_cons, List.length_replicate]
  simp only [chunks, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Nat.sub_self,
    Nat.zero_div, Nat.add_zero, replicated]
  have remainder : extra + 1 + chiMinusOne - (chiMinusOne + 1) = extra := by omega
  rw [remainder]
  omega

theorem block_count_le_ceiling_add {k : Nat} (positiveK : 0 < k) (sizes : List Nat)
    (positiveSizes : ∀ s ∈ sizes, 0 < s) :
    blockCount k sizes ≤ chunks k sizes.sum + (sizes.length - 1) := by
  cases sizes with
  | nil => simp [blockCount, chunks]
  | cons s ss =>
    have bound := block_count_le_floor positiveK (s :: ss) positiveSizes
    have nonzero : (s :: ss).sum ≠ 0 := by
      have hs := positiveSizes s List.mem_cons_self
      simp only [List.sum_cons]
      omega
    have division : ((s :: ss).sum - (s :: ss).length) / k ≤ ((s :: ss).sum - 1) / k :=
      Nat.div_le_div_right (by simp only [List.length_cons]; omega)
    simp only [chunks, nonzero, ite_false, List.length_cons, Nat.add_sub_cancel]
    simp only [List.length_cons] at bound division
    omega

theorem ceiling_le_of_capacity {k tau opt : Nat} (positiveK : 0 < k)
    (capacity : tau ≤ opt * k) : chunks k tau ≤ opt := by
  by_cases zero : tau = 0
  · simp [chunks, zero]
  · have below : (tau - 1) / k < opt :=
      (Nat.div_lt_iff_lt_mul positiveK).mpr (by omega)
    simp only [chunks, zero, ite_false]
    omega

/-- The additive correction uses the actual number of nonempty cover
color classes rather than a maximum-degree relaxation. -/
theorem block_count_le_opt_add {k opt : Nat} (positiveK : 0 < k) (sizes : List Nat)
    (positiveSizes : ∀ s ∈ sizes, 0 < s) (capacity : sizes.sum ≤ opt * k) :
    blockCount k sizes ≤ opt + (sizes.length - 1) := by
  exact Nat.le_trans (block_count_le_ceiling_add positiveK sizes positiveSizes)
    (Nat.add_le_add_right (ceiling_le_of_capacity positiveK capacity) _)

/-- The support-based multiplicative bound, written with a cleared
denominator. Divide by `nPlus` when the graph has a nonisolated vertex. -/
theorem support_ratio_bound {k opt nPlus delta : Nat} (positiveK : 0 < k) (sizes : List Nat)
    (positiveSizes : ∀ s ∈ sizes, 0 < s) (capacity : sizes.sum ≤ opt * k)
    (supportBound : nPlus ≤ sizes.sum * (delta + 1)) :
    nPlus * blockCount k sizes ≤ (nPlus + k * (delta + 1) * (sizes.length - 1)) * opt := by
  have supportCapacity : nPlus ≤ k * (delta + 1) * opt := by
    calc
      nPlus ≤ sizes.sum * (delta + 1) := supportBound
      _ ≤ (opt * k) * (delta + 1) := Nat.mul_le_mul_right _ capacity
      _ = k * (delta + 1) * opt := by ac_rfl
  have count := block_count_le_opt_add positiveK sizes positiveSizes capacity
  calc
    nPlus * blockCount k sizes ≤ nPlus * (opt + (sizes.length - 1)) :=
      Nat.mul_le_mul_left nPlus count
    _ = nPlus * opt + (sizes.length - 1) * nPlus := by
      rw [Nat.mul_add, Nat.mul_comm nPlus (sizes.length - 1)]
    _ ≤ nPlus * opt + (sizes.length - 1) * (k * (delta + 1) * opt) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ supportCapacity) _
    _ = (nPlus + k * (delta + 1) * (sizes.length - 1)) * opt := by
      rw [Nat.add_mul]
      congr 1
      ac_rfl

theorem support_max_degree_ratio_bound {k opt nPlus delta : Nat} (positiveK : 0 < k)
    (sizes : List Nat) (positiveSizes : ∀ s ∈ sizes, 0 < s)
    (capacity : sizes.sum ≤ opt * k) (supportBound : nPlus ≤ sizes.sum * (delta + 1))
    (colorBound : sizes.length ≤ delta + 1) :
    nPlus * blockCount k sizes ≤ (nPlus + k * (delta + 1) * delta) * opt := by
  have slack : sizes.length - 1 ≤ delta := by omega
  exact Nat.le_trans (support_ratio_bound positiveK sizes positiveSizes capacity supportBound)
    (Nat.mul_le_mul_right opt (Nat.add_le_add_left (Nat.mul_le_mul_left _ slack) _))

/-! ## The 37-vertex fixture -/

abbrev V := Fin 37

/-- Vertices 0 and 1 are adjacent, with two leaves each. Vertices 6–36
are isolated. Each edge is listed once. -/
def edges : List (V × V) := [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)]

def neighbors (v : V) : List V :=
  edges.flatMap fun (a, b) => if a == v then [b] else if b == v then [a] else []

def support : List V := (List.finRange 37).filter (fun v => !(neighbors v).isEmpty)

def degree : Nat := ((List.finRange 37).map (fun v => (neighbors v).length)).foldl max 0

def rank (v : V) : Nat := if v.val < 2 then v.val + 36 else v.val - 2

/-- A perfect elimination certificate: each vertex has at most one later
neighbour in this order. -/
theorem fixture_graph_parameters :
    support = [0, 1, 2, 3, 4, 5] ∧ degree = 3 ∧
    (∀ u v, rank u = rank v → u = v) ∧
    ∀ v, ((neighbors v).filter (fun u => decide (rank v < rank u))).length ≤ 1 := by
  decide

def centerCover : List V := [0, 1]
def algorithmTargets : List (List V) := [[0], [1]]
def optimalTargets : List (List V) := [[0, 4, 5]]

private theorem neighbor_has_edge {u v : V} (h : v ∈ neighbors u) :
    (u, v) ∈ edges ∨ (v, u) ∈ edges := by
  obtain ⟨⟨a, b⟩, member, found⟩ := List.mem_flatMap.mp h
  simp only at found
  split at found
  · next same =>
    have eq := beq_iff_eq.mp same
    subst a
    have eq' : v = b := List.mem_singleton.mp found
    exact .inl (eq' ▸ member)
  · split at found
    · next same =>
      have eq := beq_iff_eq.mp same
      subst b
      have eq' : v = a := List.mem_singleton.mp found
      exact .inr (eq' ▸ member)
    · cases found

theorem covers_centers : IsVertexCover neighbors centerCover := by
  have coverEdge (p : V × V) (listed : p ∈ edges) :
      p.1 ∈ centerCover ∨ p.2 ∈ centerCover := by
    simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl <;> decide
  intro u v edge
  rcases neighbor_has_edge edge with listed | listed
  · exact coverEdge (u, v) listed
  · exact (coverEdge (v, u) listed).elim Or.inr Or.inl

private theorem separates_of_edges {targets : List (List V)}
    (cuts : ∀ p ∈ edges, ∃ target ∈ targets,
      (p.1 ∈ target ∧ p.2 ∉ target) ∨ (p.2 ∈ target ∧ p.1 ∉ target)) :
    Separates neighbors targets := by
  intro u v adjacent
  rcases neighbor_has_edge adjacent with listed | listed
  · exact cuts (u, v) listed
  · obtain ⟨target, member, left | right⟩ := cuts (v, u) listed
    · exact ⟨target, member, .inr left⟩
    · exact ⟨target, member, .inl right⟩

private theorem member_of_small_cover {cover : List V} (covers : IsVertexCover neighbors cover)
    {v : V} (distinct : (neighbors v).Nodup) (largeDegree : cover.length < (neighbors v).length) :
    v ∈ cover := by
  apply Classical.byContradiction
  intro absent
  have contained : neighbors v ⊆ cover := fun _ adjacent => (covers _ _ adjacent).resolve_left absent
  exact (Nat.not_le_of_gt largeDegree) (distinct.length_le_of_subset contained)

theorem size_two_cover_contains_both_centers {cover : List V}
    (covers : IsVertexCover neighbors cover) (small : cover.length ≤ 2) :
    (0 : V) ∈ cover ∧ (1 : V) ∈ cover := by
  refine ⟨member_of_small_cover covers (by decide) ?_, member_of_small_cover covers (by decide) ?_⟩
  · change cover.length < 3
    omega
  · change cover.length < 3
    omega

theorem center_cover_is_minimum {cover : List V} (covers : IsVertexCover neighbors cover) :
    centerCover.length ≤ cover.length := by
  by_cases large : 2 ≤ cover.length
  · exact large
  · obtain ⟨h0, h1⟩ := size_two_cover_contains_both_centers covers (by omega)
    have sub : centerCover ⊆ cover := by
      intro x hx
      simp [centerCover] at hx
      rcases hx with rfl | rfl
      · exact h0
      · exact h1
    exact (show centerCover.Nodup by decide).length_le_of_subset sub

theorem algorithm_targets_are_sparse_and_separate :
    Separates neighbors algorithmTargets ∧
    (∀ target ∈ algorithmTargets, target.length ≤ 3) ∧
    (1 : V) ∈ neighbors 0 ∧ algorithmTargets.length = blockCount 3 [1, 1] := by
  refine ⟨?_, by decide, by decide, by decide⟩
  apply separates_of_edges
  intro p member
  simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> decide

theorem optimum_is_one :
    Separates neighbors optimalTargets ∧
    (∀ target ∈ optimalTargets, target.length ≤ 3) ∧ optimalTargets.length = 1 ∧
    ∀ targets, Separates neighbors targets → optimalTargets.length ≤ targets.length := by
  refine ⟨?_, by decide, rfl, ?_⟩
  · apply separates_of_edges
    intro p member
    simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro targets separates
    obtain ⟨target, member, _⟩ := separates 0 1 (by decide)
    cases targets with
    | nil => cases member
    | cons t ts => simp [optimalTargets]

/-- Clear the denominator of the printed factor before comparing. -/
theorem printed_factor_fails :
    37 * algorithmTargets.length > (37 + 3 * (degree + 1) * degree) * optimalTargets.length := by
  decide

end
end OpenCausalScience.Papers.LindgrenEtAl2018.SparseDesign
