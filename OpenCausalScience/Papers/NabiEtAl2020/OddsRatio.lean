module
public import OpenCausalScience.Probability.FiniteSummation

/-! Nabi, Bhattacharya and Shpitser (ICML 2020), Equation (2) for two
response variables at fixed values of the substantive variables. -/

namespace OpenCausalScience.Papers.NabiEtAl2020.OddsRatio

open Probability.FiniteSummation

@[expose] public section

variable {A B : Type}

def rowOdds (p : A → B → Rat) (refA : A) (a : A) (b : B) : Rat :=
  p a b / p refA b

def columnOdds (p : A → B → Rat) (refA : A) (refB b : B) : Rat :=
  p refA b / p refA refB

def oddsRatio (p : A → B → Rat) (refA a : A) (refB b : B) : Rat :=
  rowOdds p refA a b / rowOdds p refA a refB

/-- The two reference conditionals are proportional to the reference odds.
This product uses the unnormalized odds, so the cell at the reference is one. -/
def weight (p : A → B → Rat) (refA a : A) (refB b : B) : Rat :=
  (rowOdds p refA a refB * oddsRatio p refA a refB b) * columnOdds p refA refB b

theorem weight_eq_scaled_cell (p : A → B → Rat) (refA a : A) (refB b : B)
    (rowSupport : rowOdds p refA a refB ≠ 0) (columnSupport : p refA b ≠ 0) :
    weight p refA a refB b = p a b / p refA refB := by
  unfold weight oddsRatio columnOdds
  rw [Rat.mul_comm (rowOdds p refA a refB), Rat.div_mul_cancel rowSupport]
  unfold rowOdds
  simp only [Rat.div_def]
  rw [← Rat.mul_assoc, Rat.mul_assoc (p a b),
    Rat.inv_mul_cancel _ columnSupport, Rat.mul_one]

/-- At each supported stratum the reference-odds weights normalize to the
original response table. Recovering the weights from proxy observations is
a separate graph-dependent step. -/
theorem normalized_weights_eq_cell (p : A → B → Rat)
    (rows : List A) (columns : List B) (refA : A) (refB : B)
    (normalized : sumOver rows (fun a => sumOver columns (p a)) = 1)
    (referenceSupport : p refA refB ≠ 0)
    (rowSupport : ∀ a ∈ rows, rowOdds p refA a refB ≠ 0)
    (columnSupport : ∀ b ∈ columns, p refA b ≠ 0)
    (a : A) (ha : a ∈ rows) (b : B) (hb : b ∈ columns) :
    weight p refA a refB b /
        sumOver rows (fun a' => sumOver columns (weight p refA a' refB)) = p a b := by
  have total :
      sumOver rows (fun a' => sumOver columns (weight p refA a' refB)) = (p refA refB)⁻¹ := by
    rw [sum_congr _ _ (fun a' => sumOver columns (fun b' => p a' b' * (p refA refB)⁻¹))
      (fun a' ha' => sum_congr _ _ _
        (fun b' hb' => weight_eq_scaled_cell p refA a' refB b' (rowSupport a' ha') (columnSupport b' hb')))]
    simp only [sum_mul_right, normalized, Rat.one_mul]
  rw [total, weight_eq_scaled_cell p refA a refB b (rowSupport a ha) (columnSupport b hb)]
  change (p a b * (p refA refB)⁻¹) / (p refA refB)⁻¹ = p a b
  exact Rat.mul_div_cancel (by
    intro zero
    have cancel := Rat.inv_mul_cancel (p refA refB) referenceSupport
    rw [zero, Rat.zero_mul] at cancel
    contradiction)

end
end OpenCausalScience.Papers.NabiEtAl2020.OddsRatio
