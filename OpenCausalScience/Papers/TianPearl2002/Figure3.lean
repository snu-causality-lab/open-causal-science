module
public import OpenCausalScience.Probability.FiniteSummation

/-! Tian and Pearl (2002), Figure 3. The district `{V₁,V₃,V₄}`
comes from a chain of four observed vertices and separate hidden
common causes for `V₁,V₃` and `V₁,V₄`. -/

namespace OpenCausalScience.Papers.TianPearl2002.Figure3

open Probability.FiniteSummation

@[expose] public section

variable {A B C D U W : Type}

structure Model (A B C D U W : Type) where
  firstHidden : U → Rat
  secondHidden : W → Rat
  first : U → W → A → Rat
  third : B → U → C → Rat
  fourth : C → W → D → Rat

def districtFactor (m : Model A B C D U W) (us : List U) (ws : List W)
    (a : A) (b : B) (c : C) (d : D) : Rat :=
  sumOver us fun u => sumOver ws fun w =>
    (m.firstHidden u * m.third b u c) * (m.secondHidden w * m.fourth c w d) * m.first u w a

/-- Prefix factors at the vertices in the district telescope, leaving
the full joint divided by the excluded vertex's previous-prefix factor. -/
theorem prefix_product (a ab abc abcd : Rat) (abcSupport : abc ≠ 0) :
    a * (abc / ab) * (abcd / abc) = abcd / (ab / a) := by
  calc
    _ = (abc * (abcd / abc)) * (a / ab) := by
      simp only [Rat.div_def]
      grind
    _ = abcd * (a / ab) := by
      rw [Rat.mul_comm abc, Rat.div_mul_cancel abcSupport]
    _ = _ := by
      simp only [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv]

theorem marginalized_district_eq_product (m : Model A B C D U W) (as : List A)
    (us : List U) (ws : List W)
    (normalize : ∀ u ∈ us, ∀ w ∈ ws, sumOver as (m.first u w) = 1)
    (b : B) (c : C) (d : D) :
    sumOver as (fun a => districtFactor m us ws a b c d) =
      sumOver us (fun u => m.firstHidden u * m.third b u c) *
        sumOver ws (fun w => m.secondHidden w * m.fourth c w d) := by
  unfold districtFactor
  rw [sum_swap, ← sum_product]
  apply sum_congr
  intro u hu
  rw [sum_swap]
  apply sum_congr
  intro w hw
  rw [sum_mul_left, normalize u hu w hw, Rat.mul_one]

/-- The extracted factor for V₄ is invariant to the value fixed at V₂. -/
theorem extracted_fourth_factor (m : Model A B C D U W) (as : List A)
    (us : List U) (ws : List W)
    (normalize : ∀ u ∈ us, ∀ w ∈ ws, sumOver as (m.first u w) = 1)
    (b : B) (c : C) (d : D)
    (support : sumOver us (fun u => m.firstHidden u * m.third b u c) ≠ 0) :
    sumOver as (fun a => districtFactor m us ws a b c d) /
      sumOver us (fun u => m.firstHidden u * m.third b u c) =
        sumOver ws (fun w => m.secondHidden w * m.fourth c w d) := by
  rw [marginalized_district_eq_product m as us ws normalize, Rat.mul_comm]
  exact Rat.mul_div_cancel support

end
end OpenCausalScience.Papers.TianPearl2002.Figure3
