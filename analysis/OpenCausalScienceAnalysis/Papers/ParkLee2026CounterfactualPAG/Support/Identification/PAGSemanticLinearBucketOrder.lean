import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGSemanticBucketOrder
import Mathlib.Data.Fintype.EquivFin

/-! A finite tiebreaking of the verified bucket rank makes the
partial topological order linear on distinct original buckets. -/

namespace CtfLean.PAGSemanticLinearBucketOrder

open BowDownward LatentProjection FiniteExogenous PAGRootedCompletion
open PAGSemanticCircleBuckets PAGSemanticBucketOrder

variable {V : Type} {reference : Diagram V} [Finite V]

theorem actual_circle_buckets_have_linear_topological_order
    (valid : BaseMAG reference) (finite : Enumerated V) :
    ∃ rank : Quotient (circleSetoid reference) → Nat, Function.Injective rank ∧
      ∀ p x, possibleParent reference p x → bucketOf reference p ≠ bucketOf reference x →
        rank (bucketOf reference p) < rank (bucketOf reference x) := by
  classical
  let B := Quotient (circleSetoid reference)
  let _ : Fintype B := Fintype.ofFinite B
  let n := Fintype.card B
  let tiebreak : B ≃ Fin n := Fintype.equivFin B
  obtain ⟨coarse,ordered⟩ := actual_circle_buckets_have_topological_order reference valid finite
  let rank (x : B) := coarse x * n + (tiebreak x).val
  have raises {x y : B} (increase : coarse x < coarse y) : rank x < rank y := by
    calc
      rank x < coarse x * n + n := Nat.add_lt_add_left (tiebreak x).isLt _
      _ = (coarse x + 1) * n := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ coarse y * n := Nat.mul_le_mul_right n increase
      _ ≤ rank y := Nat.le_add_right _ _
  refine ⟨rank, ?_,fun p x edge different => raises (ordered p x edge different)⟩
  intro x y equal
  have same : coarse x = coarse y := by
    rcases Nat.lt_trichotomy (coarse x) (coarse y) with lower | exactEqual | upper
    · exact (Nat.ne_of_lt (raises lower) equal).elim
    · exact exactEqual
    · exact (Nat.ne_of_lt (raises upper) equal.symm).elim
  apply tiebreak.injective
  apply Fin.ext
  exact Nat.add_left_cancel (show coarse x * n + (tiebreak x).val =
    coarse x * n + (tiebreak y).val from by simpa only [rank,← same] using equal)

#print axioms actual_circle_buckets_have_linear_topological_order

end CtfLean.PAGSemanticLinearBucketOrder
