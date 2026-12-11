module
public import OpenCausalScience.Papers.HauserBuhlmann2012.EssentialGraph

/-! Choo, Shiragur and Bhattacharyya (NeurIPS 2022), Theorems 9, 11
and 13, and Lemma 17(1). The ideal-intervention criterion uses the
first differing covered reversal in the Chickering sequence.

https://proceedings.neurips.cc/paper_files/paper/2022/hash/5340b0c0b76dc0115f5cc91c20c1251d-Abstract-Conference.html -/

namespace OpenCausalScience.Papers.ChooEtAl2022.AtomicVerification

open OpenCausalScience.Papers.HauserBuhlmann2012
open OpenCausalScience.Papers.HauserBuhlmann2012.InterventionalEquivalence
open OpenCausalScience.Papers.Chickering1995.CoveredReversal
open OpenCausalScience.Papers.Chickering1995.Transformation
open OpenCausalScience.Papers.VermaPearl1990.DAGEquivalence
open OpenCausalScience.Papers.VermaPearl1990.Equivalence

@[expose] public section

variable {n : Nat}

/-- The arrow has the same parents at both ends outside the endpoints. -/
def Covered (G : DAG n) (u v : Fin n) : Prop :=
  G.edge u v = true ∧
    ∀ w, w ≠ u → w ≠ v → (G.edge w u = true ↔ G.edge w v = true)

private theorem distinct_of_arrow {G : DAG n} {u v : Fin n} (arrow : G.edge u v = true) :
    u ≠ v := by
  rintro rfl
  exact G.no_directed_cycle u (.single arrow)

private theorem opposite_absent {G : DAG n} {u v : Fin n} (arrow : G.edge u v = true) :
    G.edge v u ≠ true :=
  fun opposite => G.no_directed_cycle u (.extend (.single arrow) opposite)

theorem covered_parent_unique {G : DAG n} {u v w : Fin n}
    (first : Covered G u v) (second : Covered G w v) : u = w := by
  by_cases same : u = w
  · exact same
  · have wu := (first.2 w (Ne.symm same) (distinct_of_arrow second.1)).mpr second.1
    have uw := (second.2 u same (distinct_of_arrow first.1)).mpr first.1
    exact (opposite_absent wu uw).elim

private theorem rank_maximum (rank : Fin n → Nat) (head : Fin n) (tail : List (Fin n)) :
    ∃ v ∈ head :: tail, ∀ w ∈ head :: tail, rank w ≤ rank v := by
  induction tail generalizing head with
  | nil =>
    refine ⟨head, by simp, ?_⟩
    intro w hw
    have same : w = head := by simpa using hw
    simp [same]
  | cons x xs ih =>
    obtain ⟨v, hv, maximum⟩ := ih x
    rcases Nat.le_total (rank head) (rank v) with earlier | later
    · refine ⟨v, List.mem_cons_of_mem _ hv, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | rest
      · exact earlier
      · exact maximum _ rest
    · refine ⟨head, by simp, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | rest
      · exact Nat.le_refl _
      · exact Nat.le_trans (maximum _ rest) later

/-- Every nonempty vertex restriction of the covered-edge skeleton has
a vertex with at most one neighbor. This is the degree characterization
of an undirected forest. The directed covered edges inherit DAG ranks. -/
theorem covered_forest (G : DAG n) (vertices : List (Fin n)) (nonempty : vertices ≠ []) :
    ∃ v ∈ vertices, ∀ u ∈ vertices, ∀ w ∈ vertices,
      (Covered G u v ∨ Covered G v u) → (Covered G w v ∨ Covered G v w) → u = w := by
  cases vertices with
  | nil => exact (nonempty rfl).elim
  | cons head tail =>
    obtain ⟨v, hv, maximum⟩ := rank_maximum G.rank head tail
    refine ⟨v, hv, fun u hu w hw first second => ?_⟩
    rcases first with first | first
    · rcases second with second | second
      · exact covered_parent_unique first second
      · exact (Nat.not_lt_of_ge (maximum w hw) (G.edge_increases v w second.1)).elim
    · exact (Nat.not_lt_of_ge (maximum u hu) (G.edge_increases v u first.1)).elim

/-- The ideal-intervention experiment checks an observationally
equivalent alternative by comparing the directions exposed by every cut. -/
def Verifies (G : DAG n) (targets : List (Target n)) : Prop :=
  ∀ H : DAG n, SameSignature G H →
    (∀ target ∈ targets, SameCrossingDirections target G H) → H.edge = G.edge

theorem verifies_iff_cut_skeletons (G : DAG n) (targets : List (Target n)) :
    Verifies G targets ↔
      ∀ H : DAG n, SameSignature G H →
        (∀ target ∈ targets, SameSkeleton (cutIncoming G target) (cutIncoming H target)) →
        H.edge = G.edge := by
  constructor
  · intro verify H same cut
    exact verify H same fun t ht =>
      (cut_skeleton_iff_crossing_directions t same.1).mp (cut t ht)
  · intro verify H same crossing
    exact verify H same fun t ht =>
      (cut_skeleton_iff_crossing_directions t same.1).mpr (crossing t ht)

private theorem reversal_sameSignature {G H : DAG n} {a b : Fin n} (flip : Reversal G H a b) :
    SameSignature G H :=
  sameSkeleton_and_sameUnshieldedColliders_of_sameDConnections (sameDConnections_of_reversal flip)

private theorem reversal_crossing {G H : DAG n} {a b : Fin n} (flip : Reversal G H a b)
    (target : Target n) (together : target a = target b) :
    SameCrossingDirections target G H := by
  intro u v split
  apply flip.unchanged
  · rintro ⟨rfl, rfl⟩
    exact split together
  · rintro ⟨rfl, rfl⟩
    exact split together.symm

/-- Graphical Theorem 9. Every covered arrow in an observational class
is reversible within that class. Thus each covered arrow must be cut. -/
theorem verifies_iff_separates_covered (G : DAG n) (targets : List (Target n)) :
    Verifies G targets ↔
      ∀ u v, Covered G u v → ∃ target ∈ targets, target u ≠ target v := by
  classical
  constructor
  · intro verifies u v covered
    apply Classical.not_not.mp
    intro missing
    let H := Reversal.flip G u v covered.1 covered.2
    have flipped : Reversal G H u v :=
      Reversal.flip_is_covered_reversal G u v covered.1 covered.2
    have equal := verifies H (reversal_sameSignature flipped) (by
      intro t ht
      apply reversal_crossing flipped
      exact Classical.not_not.mp (fun separated => missing ⟨t, ht, separated⟩))
    exact opposite_absent covered.1 (by simpa only [equal] using flipped.reverse)
  · intro separates H same crossing
    cases reversal_sequence_of_same_signature same with
    | done equal => exact equal.symm
    | @next _ _ u v differing flip _ =>
      obtain ⟨t, ht, split⟩ := separates u v ⟨flip.forward, flip.parents⟩
      have forward := (crossing t ht u v split).mp differing.1
      exact (opposite_absent forward differing.2).elim

/-- A previously unresolved covered arrow is one whose endpoints were
never separated by any of the previous cuts. -/
def UnresolvedCovered (G : DAG n) (known : List (Target n)) (u v : Fin n) : Prop :=
  Covered G u v ∧ ∀ target ∈ known, target u = target v

/-- For a covered arrow, an unresolved orientation has an opposite
representative in the same observational class after all known cuts. -/
theorem unresolved_covered_iff_opposite_extension (G : DAG n) (known : List (Target n))
    (u v : Fin n) (covered : Covered G u v) :
    UnresolvedCovered G known u v ↔
      ∃ H : DAG n, SameSignature G H ∧
        (∀ target ∈ known, SameCrossingDirections target G H) ∧ H.edge v u = true := by
  constructor
  · intro unresolved
    let H := Reversal.flip G u v covered.1 covered.2
    have flipped : Reversal G H u v :=
      Reversal.flip_is_covered_reversal G u v covered.1 covered.2
    exact ⟨H, reversal_sameSignature flipped,
      fun t ht => reversal_crossing flipped t (unresolved.2 t ht), flipped.reverse⟩
  · rintro ⟨H, _, crossing, reverse⟩
    refine ⟨covered, ?_⟩
    intro t ht
    by_cases same : t u = t v
    · exact same
    · exact (opposite_absent ((crossing t ht u v same).mp covered.1) reverse).elim

/-- The same criterion applies after adding targets to existing ideal
cuts. A covered edge is unresolved exactly when its reversal preserves
the previously observed cut skeletons. -/
theorem verifies_iff_separates_unresolved_covered (G : DAG n) (known extra : List (Target n)) :
    Verifies G (known ++ extra) ↔
      ∀ u v, UnresolvedCovered G known u v → ∃ t ∈ extra, t u ≠ t v := by
  classical
  rw [verifies_iff_separates_covered]
  constructor
  · intro all u v covered
    obtain ⟨t, ht, split⟩ := all u v covered.1
    rcases List.mem_append.mp ht with previous | added
    · exact (split (covered.2 t previous)).elim
    · exact ⟨t, added, split⟩
  · intro newCuts u v covered
    by_cases separates : ∃ t ∈ known, t u ≠ t v
    · obtain ⟨t, h, split⟩ := separates
      exact ⟨t, List.mem_append_left _ h, split⟩
    · obtain ⟨t, h, split⟩ := newCuts u v
        ⟨covered, fun t ht => Classical.not_not.mp (fun different => separates ⟨t, ht, different⟩)⟩
      exact ⟨t, List.mem_append_right _ h, split⟩

def singleton (v : Fin n) : Target n := fun u => decide (u = v)

def VertexCover (G : DAG n) (known : List (Target n)) (nodes : List (Fin n)) : Prop :=
  ∀ u v, UnresolvedCovered G known u v → u ∈ nodes ∨ v ∈ nodes

private theorem singleton_splits_iff {v u w : Fin n} (distinct : u ≠ w) :
    singleton v u ≠ singleton v w ↔ u = v ∨ w = v := by
  by_cases left : u = v
  · have right : w ≠ v := fun same => distinct (left.trans same.symm)
    simp [singleton, left, right]
  · by_cases right : w = v <;> simp [singleton, left, right]

theorem atomic_verifies_iff_vertex_cover (G : DAG n) (known : List (Target n))
    (nodes : List (Fin n)) :
    Verifies G (known ++ nodes.map singleton) ↔ VertexCover G known nodes := by
  rw [verifies_iff_separates_unresolved_covered]
  constructor
  · intro sep u v covered
    obtain ⟨t, ht, split⟩ := sep u v covered
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    rcases (singleton_splits_iff (distinct_of_arrow covered.1.1)).mp split with rfl | rfl
    · exact .inl hc
    · exact .inr hc
  · intro cover u v covered
    rcases cover u v covered with hu | hv
    · exact ⟨singleton u, List.mem_map.mpr ⟨u, hu, rfl⟩,
        (singleton_splits_iff (distinct_of_arrow covered.1.1)).mpr (.inl rfl)⟩
    · exact ⟨singleton v, List.mem_map.mpr ⟨v, hv, rfl⟩,
        (singleton_splits_iff (distinct_of_arrow covered.1.1)).mpr (.inr rfl)⟩

/-- Any additive atomic cost has the same verifying and vertex-cover
minimizers. For Eq. (1), the per-vertex cost is `α * w v + β`; distinct
lists represent intervention sets. Constant cost 1 gives Theorem 11. -/
theorem optimal_atomic_iff_minimum_weight_cover (G : DAG n) (known : List (Target n))
    {Cost : Type} [Add Cost] [OfNat Cost 0] [LE Cost] (weight : Fin n → Cost)
    (nodes : List (Fin n)) :
    (nodes.Nodup ∧ Verifies G (known ++ nodes.map singleton) ∧
      ∀ alternative : List (Fin n), alternative.Nodup → Verifies G (known ++ alternative.map singleton) →
        (nodes.map weight).sum ≤ (alternative.map weight).sum) ↔
    (nodes.Nodup ∧ VertexCover G known nodes ∧
      ∀ alternative : List (Fin n), alternative.Nodup → VertexCover G known alternative →
        (nodes.map weight).sum ≤ (alternative.map weight).sum) := by
  simp only [atomic_verifies_iff_vertex_cover]

/-- For atomic interventions, Eq. (1) is the sum of the transformed
vertex costs. Rational coefficients give exact reproducible objectives. -/
theorem atomic_objective_eq_transformed_weight (nodes : List (Fin n)) (w : Fin n → Rat)
    (α β : Rat) :
    (nodes.map fun v => α * w v + β).sum = α * (nodes.map w).sum + β * (nodes.length : Rat) := by
  induction nodes with
  | nil => simp [Rat.zero_add]
  | cons head tail ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Rat.natCast_add,
      Rat.mul_add, Rat.mul_one, Rat.natCast_ofNat]
    simp [Rat.add_assoc, Rat.add_left_comm, Rat.add_comm]

end
end OpenCausalScience.Papers.ChooEtAl2022.AtomicVerification
