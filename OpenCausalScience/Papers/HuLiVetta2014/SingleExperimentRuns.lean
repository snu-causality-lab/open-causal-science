module

public import OpenCausalScience.Papers.HauserBuhlmann2014.CompleteGraph
public import OpenCausalScience.Papers.RaskuttiUhler2018.SparsestPermutation

/-!
# Runs after a single clique intervention

This module formalizes the deterministic part of the proof of Theorem 3.1
of Hu, Li and Vetta (NeurIPS 2014). The initial skeleton is complete,
the true order is the index order, and an ideal target reveals every
crossing arrow. It gives no bound on the expected number of experiments.
https://proceedings.neurips.cc/paper_files/paper/2014/file/8d2b9ed03b9f254b0f11c388573b7466-Paper.pdf#page=6
-/

namespace OpenCausalScience.Papers.HuLiVetta2014.SingleExperimentRuns

open OpenCausalScience.Papers.HauserBuhlmann2012.InterventionalEquivalence
open OpenCausalScience.Papers.HauserBuhlmann2014.CompleteGraph (indexComplete rankedComplete)
open OpenCausalScience.Papers.RaskuttiUhler2018 (allOrders)
open OpenCausalScience.Papers.VermaPearl1990.DAGEquivalence (Adjacent)

@[expose] public section

variable {n : Nat}

/-- For `u ≤ v`, both vertices belong to one run exactly when target
membership is constant throughout their closed index interval. -/
def SameRun (target : Target n) (u v : Fin n) : Prop :=
  ∀ w, u ≤ w → w ≤ v → target w = target u

private theorem cross_lt {target : Target n} {rank : Fin n → Nat}
    (agrees : SameCrossingDirections target (indexComplete n) (rankedComplete rank))
    {x y : Fin n} (split : target x ≠ target y) (before : x < y) : rank x < rank y :=
  of_decide_eq_true ((agrees x y split).mp (decide_eq_true before))

/-- A crossing edge gives the order directly. If the endpoints of a
pair have the same target membership but lie in different runs, a
vertex between them gives two crossing edges and forces the order. -/
theorem different_runs_are_oriented {target : Target n} {rank : Fin n → Nat}
    (agrees : SameCrossingDirections target (indexComplete n) (rankedComplete rank))
    {u v : Fin n} (before : u < v) (differentRuns : ¬ SameRun target u v) :
    rank u < rank v := by
  by_cases split : target u ≠ target v
  · exact cross_lt agrees split before
  · obtain ⟨w, uw, wv, different⟩ : ∃ w, u ≤ w ∧ w ≤ v ∧ target w ≠ target u := by
      apply Classical.byContradiction
      intro none
      apply differentRuns
      intro w uw wv
      apply Classical.byContradiction
      intro differs
      exact none ⟨w, uw, wv, differs⟩
    have endpoints : target u = target v := Classical.not_not.mp split
    have different' : target w ≠ target v := fun equal => different (equal.trans endpoints.symm)
    have beforeW : u < w :=
      Nat.lt_of_le_of_ne uw (fun equal => different (congrArg target (Fin.ext equal).symm))
    have afterW : w < v :=
      Nat.lt_of_le_of_ne wv (fun equal => different' (congrArg target (Fin.ext equal)))
    exact Nat.lt_trans (cross_lt agrees different.symm beforeW)
      (cross_lt agrees different' afterW)

private def swap (u v w : Fin n) : Fin n :=
  if w = u then v else if w = v then u else w

private theorem swap_involutive {u v : Fin n} (distinct : u ≠ v) (w : Fin n) :
    swap u v (swap u v w) = w := by
  by_cases wu : w = u
  · subst w
    simp [swap, distinct.symm]
  · by_cases wv : w = v
    · subst w
      simp [swap, distinct.symm]
    · simp [swap, wu, wv]

private theorem comparisons_outside_run {target : Target n} {u v w : Fin n}
    (before : u < v) (run : SameRun target u v) (other : target w ≠ target u) :
    (u.val < w.val ↔ v.val < w.val) ∧ (w.val < u.val ↔ w.val < v.val) := by
  have outside : w.val < u.val ∨ v.val < w.val := by
    by_cases low : w < u
    · exact .inl low
    · exact .inr (Nat.lt_of_not_ge fun high => other (run w (Nat.le_of_not_gt low) high))
  have uv : u.val < v.val := before
  rcases outside with left | right
  · exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem swapping_within_run_preserves_crossing_directions
    {target : Target n} {u v : Fin n} (before : u < v) (run : SameRun target u v) :
    SameCrossingDirections target (indexComplete n)
      (rankedComplete fun w => (swap u v w).val) := by
  intro x y split
  change decide (x.val < y.val) = true ↔
    decide ((swap u v x).val < (swap u v y).val) = true
  simp only [decide_eq_true_eq]
  have distinct : u ≠ v := Fin.ne_of_lt before
  have same : target v = target u := run v (Fin.le_of_lt before) (Fin.le_refl _)
  have fixed {w : Fin n} (other : target w ≠ target u) : swap u v w = w := by
    have neU : w ≠ u := fun e => other (congrArg target e)
    have neV : w ≠ v := fun e => other ((congrArg target e).trans same)
    simp [swap, neU, neV]
  by_cases xu : x = u
  · subst x
    rw [show swap u v u = v by simp [swap], fixed split.symm]
    exact (comparisons_outside_run before run split.symm).1
  by_cases xv : x = v
  · subst x
    have other : target y ≠ target u := fun e => split (same.trans e.symm)
    rw [show swap u v v = u by simp [swap, distinct.symm], fixed other]
    exact (comparisons_outside_run before run other).1.symm
  have xFixed : swap u v x = x := by simp [swap, xu, xv]
  rw [xFixed]
  by_cases yu : y = u
  · subst y
    rw [show swap u v u = v by simp [swap]]
    exact (comparisons_outside_run before run split).2
  by_cases yv : y = v
  · subst y
    have other : target x ≠ target u := fun e => split (e.trans same.symm)
    rw [show swap u v v = u by simp [swap, distinct.symm]]
    exact (comparisons_outside_run before run other).2.symm
  simp [swap, yu, yv]

/-- An edge can be reversed in a compatible complete order exactly
when its endpoints lie in a common run. Swapping the endpoints
witnesses reversibility and preserves the complete skeleton. -/
theorem reversed_in_compatible_order_iff_same_run {target : Target n} {u v : Fin n}
    (before : u < v) :
    (∃ rank : Fin n → Nat, (∀ x y, rank x = rank y → x = y) ∧
      SameCrossingDirections target (indexComplete n) (rankedComplete rank) ∧
      rank v < rank u) ↔ SameRun target u v := by
  constructor
  · rintro ⟨rank, _, agrees, reverse⟩
    apply Classical.byContradiction
    intro different
    exact Nat.lt_asymm (different_runs_are_oriented agrees before different) reverse
  · intro run
    have distinct : u ≠ v := Fin.ne_of_lt before
    refine ⟨fun w => (swap u v w).val, ?_, swapping_within_run_preserves_crossing_directions before run, ?_⟩
    · intro x y equal
      have swappedEqual : swap u v x = swap u v y := Fin.ext equal
      simpa only [swap_involutive distinct] using congrArg (swap u v) swappedEqual
    · have original : u.val < v.val := before
      simpa [swap, distinct.symm] using original

private theorem complete_rank_adjacency {rank : Fin n → Nat}
    (injective : ∀ x y, rank x = rank y → x = y) (x y : Fin n) :
    Adjacent (rankedComplete rank) x y ↔ x ≠ y := by
  constructor
  · rintro (arrow | arrow) rfl <;> exact Nat.lt_irrefl _ (of_decide_eq_true arrow)
  · intro ne
    rcases Nat.lt_or_gt_of_ne (fun e => ne (injective x y e)) with lt | gt
    · exact .inl (decide_eq_true lt)
    · exact .inr (decide_eq_true gt)

/-- The same criterion using the mutilated skeleton of the
perfect-intervention graph as the observation. -/
theorem reversed_after_cut_iff_same_run {target : Target n} {u v : Fin n} (before : u < v) :
    (∃ rank : Fin n → Nat, (∀ x y, rank x = rank y → x = y) ∧
      SameSkeleton (cutIncoming (indexComplete n) target) (cutIncoming (rankedComplete rank) target) ∧
      (rankedComplete rank).edge v u = true) ↔ SameRun target u v := by
  rw [← reversed_in_compatible_order_iff_same_run before]
  constructor <;> rintro ⟨rank, injective, cut, reverse⟩
  all_goals
    have same : SameSkeleton (indexComplete n) (rankedComplete rank) :=
      fun x y => (complete_rank_adjacency (fun _ _ e => Fin.ext e) x y).trans
        (complete_rank_adjacency injective x y).symm
  · exact ⟨rank, injective, (cut_skeleton_iff_crossing_directions target same).mp cut,
      of_decide_eq_true reverse⟩
  · exact ⟨rank, injective, (cut_skeleton_iff_crossing_directions target same).mpr cut,
      decide_eq_true reverse⟩

def exampleTarget (v : Fin 5) : Bool := v == 2 || v == 3

def agreesWithExample (order : List (Fin 5)) : Bool :=
  (List.finRange 5).all fun u => (List.finRange 5).all fun v =>
    exampleTarget u == exampleTarget v || ((u < v) == (order.idxOf u < order.idxOf v))

def exampleOrders : List (List (Fin 5)) := (allOrders 5).filter agreesWithExample

def exampleReversiblePairs : List (Fin 5 × Fin 5) :=
  (List.finRange 5).flatMap fun u =>
    ((List.finRange 5).filter fun v =>
      u < v && exampleOrders.any (fun order => order.idxOf v < order.idxOf u)).map
      (fun v => (u, v))

/-- In the order A, B, C, D, E with target {C,D}, the remaining
undirected edges are A–B and C–D and there are four compatible orders. -/
theorem five_vertex_cut_replay :
    exampleOrders.length = 4 ∧ exampleReversiblePairs = [(0, 1), (2, 3)] := by
  cbv

end

end OpenCausalScience.Papers.HuLiVetta2014.SingleExperimentRuns
