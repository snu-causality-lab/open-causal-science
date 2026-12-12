module
public import OpenCausalScience.Papers.RaskuttiUhler2018.SparsestPermutation
public import OpenCausalScience.Probability.FiniteSummation

/-! # Intervention feedback for supplied ICA matching support

The support is indexed by observed column and then by recovered row.
The score conditions on an exact row observation and a uniform list of
currently surviving matchings. -/

namespace OpenCausalScience.Papers.SharifianEtAl2025.MatchingInterventions

open OpenCausalScience.Papers.RaskuttiUhler2018 (permutations mem_permutations_iff)
open OpenCausalScience.Probability.FiniteSummation (sumOver sum_congr sum_map sum_mul_left sum_point sum_swap)

@[expose] public section

variable {n : Nat}

/-- Every chosen row-column entry of the proposed permutation is in the support. -/
def compatible (support : Fin n → Fin n → Bool) (rows : List (Fin n)) : Bool :=
  ((List.finRange n).zip rows).all fun (column, row) => support column row

def supportMatchings (support : Fin n → Fin n → Bool) : List (List (Fin n)) :=
  (permutations (List.finRange n)).filter (compatible support)

theorem mem_support_matchings_iff (support : Fin n → Fin n → Bool) (rows : List (Fin n)) :
    rows ∈ supportMatchings support ↔ rows.Perm (List.finRange n) ∧ compatible support rows = true := by
  rw [supportMatchings, List.mem_filter, mem_permutations_iff]

/-- Retain the assignments with the row revealed by an intervention on the column. -/
def observe (candidates : List (List (Fin n))) (column row : Fin n) : List (List (Fin n)) :=
  candidates.filter fun rows => rows[column.val]? == some row

theorem mem_observe_iff (candidates : List (List (Fin n))) (column row : Fin n)
    (rows : List (Fin n)) :
    rows ∈ observe candidates column row ↔ rows ∈ candidates ∧ rows[column.val]? = some row := by
  simp [observe]

def outcomeCounts (candidates : List (List (Fin n))) (column : Fin n) : List Nat :=
  (List.finRange n).map fun row => (observe candidates column row).length

private theorem filter_length_eq_indicator_sum {A : Type} (values : List A) (selected : A → Bool) :
    ((values.filter selected).length : Rat) =
      sumOver values (fun value => if selected value then 1 else 0) := by
  induction values with
  | nil => rfl
  | cons value values ih =>
    simp only [sumOver] at ih
    cases which : selected value
    · simpa [which, sumOver, Rat.zero_add] using ih
    · simp [which, sumOver, Rat.natCast_add, ih, Rat.add_comm]

/-- Each candidate of length `n` contributes to exactly one outcome of the selected column. -/
theorem outcome_counts_sum (candidates : List (List (Fin n))) (column : Fin n)
    (complete : ∀ rows ∈ candidates, rows.length = n) :
    (outcomeCounts candidates column).sum = candidates.length := by
  have castSum (counts : List Nat) : (counts.sum : Rat) = sumOver counts (fun k => (k : Rat)) := by
    induction counts with
    | nil => rfl
    | cons count counts ih => simp [sumOver, Rat.natCast_add, ih]
  apply Rat.natCast_inj.mp
  rw [castSum, outcomeCounts, sum_map]
  simp only [observe, filter_length_eq_indicator_sum]
  rw [sum_swap]
  have all := filter_length_eq_indicator_sum candidates (fun _ => true)
  have allCandidates : candidates.filter (fun _ => true) = candidates := by simp
  simp only [allCandidates, ↓reduceIte] at all
  rw [all]
  apply sum_congr
  intro rows member
  have inRange : column.val < rows.length := by rw [complete rows member]; exact column.isLt
  have point : rows[column.val]? = some (rows[column.val]'inRange) :=
    (List.getElem?_eq_some_getElem_iff inRange).mpr trivial
  simp only [point, beq_iff_eq, Option.some.injEq]
  simpa only [List.mem_finRange, ↓reduceIte, eq_comm] using
    sum_point (List.finRange n) rows[column.val] (1 : Rat) (List.nodup_finRange n)

theorem support_matching_outcome_counts_sum (support : Fin n → Fin n → Bool) (column : Fin n) :
    (outcomeCounts (supportMatchings support) column).sum = (supportMatchings support).length := by
  apply outcome_counts_sum
  intro rows member
  simpa using (mem_support_matchings_iff support rows).mp member |>.1.length_eq

def rowProbability (size count : Nat) : Rat :=
  (count : Rat) / (size : Rat)

/-- Expected eliminations for uniform candidates and a full partition into row outcomes. -/
def expectedEliminations (size : Nat) (counts : List Nat) : Rat :=
  sumOver counts fun count => rowProbability size count * ((size : Rat) - (count : Rat))

/-- Equation (8), with outcome probabilities supplied by row-fiber counts. -/
theorem expected_eliminations_eq_probability_sum (size : Nat) (counts : List Nat)
    (nonempty : size ≠ 0) :
    expectedEliminations size counts =
      (size : Rat) *
        sumOver counts (fun count => rowProbability size count * (1 - rowProbability size count)) := by
  rw [expectedEliminations, ← sum_mul_left]
  apply sum_congr
  intro count _
  have nonzero : (size : Rat) ≠ 0 := fun h => nonempty (Rat.natCast_eq_zero_iff.mp h)
  have restored : (size : Rat) * rowProbability size count = (count : Rat) := by
    rw [Rat.mul_comm, rowProbability, Rat.div_mul_cancel nonzero]
  have remaining : (size : Rat) * (1 - rowProbability size count) =
      (size : Rat) - (count : Rat) := by
    simp only [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_one, Rat.mul_neg, restored]
  rw [← remaining, ← Rat.mul_assoc, Rat.mul_comm (rowProbability size count) (size : Rat),
    Rat.mul_assoc]

/-- Diagonal support and the off-diagonal entries A→row 2, B→row 0, C→row 1. -/
def diagonalAndCycle (column row : Fin 3) : Bool :=
  (column == row) || (row.val == (column.val + 2) % 3)

theorem diagonal_and_cycle_intervention :
    let candidates := supportMatchings diagonalAndCycle
    candidates = [[0, 1, 2], [2, 0, 1]] ∧
      outcomeCounts candidates 0 = [1, 0, 1] ∧
      expectedEliminations candidates.length (outcomeCounts candidates 0) = 1 ∧
      observe candidates 0 2 = [[2, 0, 1]] := by
  decide +kernel

theorem diagonal_only_intervention :
    let candidates := supportMatchings (n := 2) (fun column row => column == row)
    candidates = [[0, 1]] ∧
      outcomeCounts candidates 0 = [1, 0] ∧
      expectedEliminations candidates.length (outcomeCounts candidates 0) = 0 ∧
      supportMatchings (n := 2) (fun _ _ => false) = [] := by
  decide +kernel

end
end OpenCausalScience.Papers.SharifianEtAl2025.MatchingInterventions
