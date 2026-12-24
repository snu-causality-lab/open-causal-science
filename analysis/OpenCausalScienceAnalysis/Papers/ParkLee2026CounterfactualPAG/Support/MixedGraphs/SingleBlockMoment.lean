import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SingletonPartitionExtension
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

/-! The selected row moment strictly increases when a single nonsingleton
block gains a positive cumulant and all other nonsingleton blocks stay zero. -/

namespace CtfLean.SingleBlockMoment

open CombinatorialCumulants SingletonPartitionExtension
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def baseline (mean : V → ℝ) : Family (fun _ : V => Unit) ℝ :=
  fun block _ => if block.card = 1 then ∏ v : ↥block, mean v.val else 0

noncomputable def shifted (mean : V → ℝ) (changed : Finset V) (size : ℝ) :
    Family (fun _ : V => Unit) ℝ :=
  fun block request => baseline mean block request + if block = changed then size else 0

theorem partition_moment_strict (mean : V → ℝ) (positive : ∀ v, 0 < mean v)
    {active changed : Finset V} (within : changed ⊆ active)
    (atLeastTwo : 1 < changed.card) {size : ℝ} (positiveSize : 0 < size) :
    partitionMoment (baseline mean) active (fun _ => ()) <
      partitionMoment (shifted mean changed size) active (fun _ => ()) := by
  classical
  have pointNonnegative (block : Finset V) (requested : (v : ↥block) → Unit) :
      0 ≤ baseline mean block requested := by
    unfold baseline
    split
    · exact Finset.prod_nonneg (fun v _ => (positive v.val).le)
    · exact le_rfl
  have pointMonotone (block : Finset V) (requested : (v : ↥block) → Unit) :
      baseline mean block requested ≤ shifted mean changed size block requested := by
    unfold shifted
    exact le_add_of_nonneg_right (by split; exacts [positiveSize.le, le_rfl])
  have restrictPieceNonnegative (p : Partition active) :
      partProduct (baseline mean) (fun _ => ()) p ≤
        partProduct (shifted mean changed size) (fun _ => ()) p := by
    unfold partProduct
    apply Finset.prod_le_prod₀
    · intro piece _
      exact pointNonnegative piece.val _
    · intro piece _
      exact pointMonotone piece.val _
  have nonempty : changed.Nonempty := Finset.card_pos.mp (lt_trans Nat.zero_lt_one atLeastTwo)
  let chosen := extend within (singlePart changed nonempty)
  have parts : chosen.val = {changed} ∪ outsideSingletons active changed := rfl
  have chosenZero : partProduct (baseline mean) (fun _ => ()) chosen = 0 := by
    have memBlock : changed ∈ chosen.val := by simp [parts]
    let part : ↥chosen.val := ⟨changed, memBlock⟩
    unfold partProduct
    apply Finset.prod_eq_zero (Finset.mem_attach _ part)
    simp [baseline, part, (Nat.ne_of_gt atLeastTwo)]
  have chosenPositive : 0 < partProduct (shifted mean changed size) (fun _ => ()) chosen := by
    unfold partProduct
    apply Finset.prod_pos
    intro piece _
    have member : piece.val ∈ {changed} ∪ outsideSingletons active changed :=
      Eq.mp (congrArg (fun collection : Finset (Finset V) => piece.val ∈ collection) parts) piece.property
    rw [Finset.mem_union, Finset.mem_singleton] at member
    rcases member with same | singleton
    · rw [shifted, ite_eq_left same]
      exact add_pos_of_nonneg_of_pos (pointNonnegative _ _) positiveSize
    · have hCard : piece.val.card = 1 := by
        obtain ⟨v, _, same⟩ := Finset.mem_image.mp singleton
        rw [← same, Finset.card_singleton]
      exact lt_of_lt_of_le (by
        unfold baseline
        rw [ite_eq_left hCard]
        exact Finset.prod_pos (fun v _ => positive v.val)) (pointMonotone _ _)
  unfold partitionMoment
  apply Finset.sum_lt_sum (fun p _ => restrictPieceNonnegative p)
  exact ⟨chosen, Finset.mem_univ _, by rw [chosenZero]; exact chosenPositive⟩

#print axioms partition_moment_strict

end CtfLean.SingleBlockMoment
