module
public import OpenCausalScience.Papers.LauritzenEtAl1990.CoordinateSummation

/-! # Eliminating the complement of an ancestral set

Removing omitted vertices in decreasing rank produces a sink order.
Commutativity of the coordinate sums allows any order with the same
vertices. This is the marginalization of a normalized recursive product.
-/

namespace OpenCausalScience.Papers.LauritzenEtAl1990.AncestralElimination

open KernelElimination CoordinateSummation
open Probability.FiniteSummation

@[expose] public section

variable {n : Nat} {A : Type}

private theorem sinks_of_rank (G : DAG n) (removed kept : List (Fin n))
    (unique : removed.Nodup)
    (decreasing : removed.Pairwise fun u v => G.rank v ≤ G.rank u)
    (fresh : ∀ u ∈ removed, u ∉ kept)
    (noKeptChild : ∀ u ∈ removed, ∀ v ∈ kept, G.edge u v = false) :
    SinkOrder G kept removed := by
  induction removed with
  | nil => exact .nil
  | cons v remaining ih =>
    have distinct := List.nodup_cons.mp unique
    have ranks := List.pairwise_cons.mp decreasing
    apply SinkOrder.cons
    · intro member
      rcases List.mem_append.mp member with earlier | retained
      · exact distinct.1 earlier
      · exact fresh v List.mem_cons_self retained
    · intro child member
      rcases List.mem_append.mp member with earlier | retained
      · apply Bool.eq_false_iff.mpr
        intro edge
        exact (Nat.not_lt_of_ge (ranks.1 child earlier)) (G.edge_increases _ _ edge)
      · exact noKeptChild v List.mem_cons_self child retained
    · exact ih distinct.2 ranks.2
        (fun u hu => fresh u (List.mem_cons_of_mem _ hu))
        (fun u hu => noKeptChild u (List.mem_cons_of_mem _ hu))

/-- The omitted vertices of any finite list admit a sink order if the
kept vertices are closed under parents in the DAG. -/
theorem exists_sinkOrder (G : DAG n) (vertices : List (Fin n))
    (keep : Fin n → Bool) (unique : vertices.Nodup)
    (closed : ∀ u v, G.edge u v = true → keep v = true → keep u = true) :
    ∃ removed, removed.Perm (vertices.filter fun v => !keep v) ∧
      SinkOrder G (vertices.filter keep) removed := by
  let candidates := vertices.filter fun u => !keep u
  let rankOrder : Fin n → Fin n → Bool := fun u v => decide (G.rank v ≤ G.rank u)
  let removed := candidates.mergeSort rankOrder
  have perm : removed.Perm candidates := List.mergeSort_perm ..
  refine ⟨removed, perm, sinks_of_rank G removed (vertices.filter keep)
    (perm.symm.nodup (List.Nodup.sublist List.filter_sublist unique)) ?_ ?_ ?_⟩
  · have h : removed.Pairwise fun u v => rankOrder u v = true :=
      List.pairwise_mergeSort (le := rankOrder)
        (fun _ _ _ first second => decide_eq_true (Nat.le_trans
          (of_decide_eq_true second) (of_decide_eq_true first)))
        (by intro u v; simp [rankOrder, Nat.le_total])
        candidates
    simpa only [rankOrder, decide_eq_true_eq] using h
  · intro u member kept
    have discarded := (List.mem_filter.mp (perm.mem_iff.mp member)).2
    simp [(List.mem_filter.mp kept).2] at discarded
  · intro u member v kept
    have discarded := (List.mem_filter.mp (perm.mem_iff.mp member)).2
    apply Bool.eq_false_iff.mpr
    intro edge
    simp [closed u v edge (List.mem_filter.mp kept).2] at discarded

/-- Summing the original joint over the omitted vertices leaves the
product on the ancestral set. The original list can be a sublist of
vertices and the sum can use any order with the given membership. -/
theorem marginalize_omitted {G : DAG n} {states : List A} (K : Kernels G states)
    (vertices : List (Fin n)) (keep : Fin n → Bool) (unique : vertices.Nodup)
    (closed : ∀ u v, G.edge u v = true → keep v = true → keep u = true)
    (order : List (Fin n)) (omitted : order.Perm (vertices.filter fun v => !keep v)) :
    marginalize states (density K vertices) order = density K (vertices.filter keep) := by
  obtain ⟨removed, perm, valid⟩ := exists_sinkOrder G vertices keep unique closed
  have filters : ((vertices.filter fun v => !keep v) ++ vertices.filter keep).Perm vertices := by
    simpa only [Bool.not_not] using List.filter_append_perm (fun v => !keep v) vertices
  have partition : (removed ++ vertices.filter keep).Perm vertices :=
    (perm.append (List.Perm.refl _)).trans filters
  have densities : density K vertices = density K (removed ++ vertices.filter keep) := by
    funext x
    exact productOver_perm _ partition.symm
  calc
    _ = marginalize states (density K vertices) removed :=
      marginalize_perm states _ (omitted.trans perm.symm)
    _ = _ := by rw [densities, marginalize_sinks K _ _ valid]

end
end OpenCausalScience.Papers.LauritzenEtAl1990.AncestralElimination
