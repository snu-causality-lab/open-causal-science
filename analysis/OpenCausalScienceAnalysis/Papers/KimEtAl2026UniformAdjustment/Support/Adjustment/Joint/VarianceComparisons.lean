import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace NPAdjustment

open scoped BigOperators

/-- Finite integration; probability normalization is stated separately where needed. -/
def average {ι : Type*} [Fintype ι] (w f : ι → ℝ) : ℝ :=
  ∑ i, w i * f i

theorem average_add {ι : Type*} [Fintype ι] (w f g : ι → ℝ) :
    average w (fun i => f i + g i) = average w f + average w g := by
  simp only [average, mul_add, Finset.sum_add_distrib]

theorem average_sub {ι : Type*} [Fintype ι] (w f g : ι → ℝ) :
    average w (fun i => f i - g i) = average w f - average w g := by
  simp only [average, mul_sub, Finset.sum_sub_distrib]

theorem average_const {ι : Type*} [Fintype ι] (w : ι → ℝ) (c : ℝ) :
    average w (fun _ => c) = (∑ i, w i) * c := by
  simp only [average, Finset.sum_mul]

theorem average_scale {ι : Type*} [Fintype ι] (w f : ι → ℝ) (c : ℝ) :
    average w (fun i => c * f i) = c * average w f := by
  unfold average
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem average_swap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (f : ι → κ → ℝ) :
    average w (fun i => ∑ j, f i j) = ∑ j, average w (fun i => f i j) := by
  simp only [average, Finset.mul_sum]
  exact Finset.sum_comm

theorem average_nonneg {ι : Type*} [Fintype ι] {w f : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ average w f :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hf i))

/-- Exact weighted-square certificate for the Cauchy--Schwarz step. -/
theorem action_gap_identity {ι : Type*} [Fintype ι] (e x : ι → ℝ)
    (he : ∀ i, 0 < e i) (he_sum : ∑ i, e i = 1) :
    (∑ i, x i ^ 2 / e i) - (∑ i, x i) ^ 2 =
      average e (fun i => (x i / e i - ∑ j, x j) ^ 2) := by
  let c := ∑ i, x i
  change (∑ i, x i ^ 2 / e i) - c ^ 2 = ∑ i, e i * (x i / e i - c) ^ 2
  calc
    _ = (∑ i, x i ^ 2 / e i) - (∑ i, (2 * c) * x i) + (∑ i, e i * c ^ 2) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, he_sum]
      change (∑ i, x i ^ 2 / e i) - c ^ 2 =
        (∑ i, x i ^ 2 / e i) - (2 * c) * c + 1 * c ^ 2
      ring
    _ = ∑ i, (x i ^ 2 / e i - (2 * c) * x i + e i * c ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = _ := Finset.sum_congr rfl (fun i _ => by
      field_simp [(he i).ne']
      ring)

theorem action_gap_nonneg {ι : Type*} [Fintype ι] (e x : ι → ℝ)
    (he : ∀ i, 0 < e i) (he_sum : ∑ i, e i = 1) :
    0 ≤ (∑ i, x i ^ 2 / e i) - (∑ i, x i) ^ 2 := by
  rw [action_gap_identity e x he he_sum]
  exact average_nonneg (fun i => (he i).le) (fun _ => sq_nonneg _)

/-- Squared deviations around two centers, averaged within a coarse stratum. -/
theorem average_square_shift {ι : Type*} [Fintype ι] (w f : ι → ℝ) (m c : ℝ)
    (hw : ∑ i, w i = 1) (hm : average w f = m) :
    average w (fun i => (f i - c) ^ 2) =
      average w (fun i => (f i - m) ^ 2) + (m - c) ^ 2 := by
  have centered : average w (fun i => f i - m) = 0 := by
    rw [average_sub, average_const, hw, hm]
    ring
  calc
    _ = average w (fun i =>
        (f i - m) ^ 2 + 2 * (m - c) * (f i - m) + (m - c) ^ 2) := by
      unfold average
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by
      rw [average_add, average_add, average_scale, centered, average_const, hw]
      ring

/-- Exact reciprocal Jensen gap in one coarse stratum. -/
theorem reciprocal_gap_identity {ι : Type*} [Fintype ι] (w e : ι → ℝ) (m : ℝ)
    (he : ∀ i, 0 < e i) (hm : 0 < m) (hw : ∑ i, w i = 1)
    (hmean : average w e = m) :
    average w (fun i => (e i)⁻¹) - m⁻¹ =
      average w (fun i => (e i - m) ^ 2 / (e i * m ^ 2)) := by
  have centered : average w (fun i => e i - m) = 0 := by
    rw [average_sub, average_const, hw, hmean]
    ring
  calc
    _ = average w (fun i => (e i)⁻¹ - m⁻¹ + (m ^ 2)⁻¹ * (e i - m)) := by
      rw [average_add, average_sub, average_const, hw, average_scale, centered]
      ring
    _ = _ := by
      unfold average
      exact Finset.sum_congr rfl (fun i _ => by
        change w i * ((e i)⁻¹ - m⁻¹ + (m ^ 2)⁻¹ * (e i - m)) =
          w i * ((e i - m) ^ 2 / (e i * m ^ 2))
        field_simp [(he i).ne', hm.ne']
        ring)

theorem reciprocal_gap_nonneg {ι : Type*} [Fintype ι] (w e : ι → ℝ) (m : ℝ)
    (he : ∀ i, 0 < e i) (hm : 0 < m) (hw : ∑ i, w i = 1)
    (hmean : average w e = m) (hw_nonneg : ∀ i, 0 ≤ w i) :
    0 ≤ average w (fun i => (e i)⁻¹) - m⁻¹ := by
  rw [reciprocal_gap_identity w e m he hm hw hmean]
  exact average_nonneg hw_nonneg (fun i =>
    div_nonneg (sq_nonneg _) (mul_nonneg (he i).le (sq_nonneg _)))

theorem reciprocal_gap_pos {ι : Type*} [Fintype ι] (w e : ι → ℝ) (m : ℝ)
    (he : ∀ i, 0 < e i) (hm : 0 < m) (hw : ∑ i, w i = 1)
    (hmean : average w e = m) (hw_nonneg : ∀ i, 0 ≤ w i)
    (i : ι) (hi : 0 < w i) (hne : e i ≠ m) :
    0 < average w (fun j => (e j)⁻¹) - m⁻¹ := by
  rw [reciprocal_gap_identity w e m he hm hw hmean]
  change 0 < ∑ j, w j * ((e j - m) ^ 2 / (e j * m ^ 2))
  have hn : ∀ j, 0 ≤ w j * ((e j - m) ^ 2 / (e j * m ^ 2)) := fun j =>
    mul_nonneg (hw_nonneg j) (div_nonneg (sq_nonneg _) (mul_nonneg (he j).le (sq_nonneg _)))
  have hp : 0 < w i * ((e i - m) ^ 2 / (e i * m ^ 2)) :=
    mul_pos hi (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      (mul_pos (he i) (pow_pos hm _)))
  exact Finset.sum_pos' (fun j _ => hn j) ⟨i, Finset.mem_univ i, hp⟩

/-- The residual term of (app-contrast) in one stratum. -/
noncomputable def residual {α : Type*} [Fintype α] (coeff e v : α → ℝ) : ℝ :=
  ∑ a, coeff a ^ 2 * v a / e a

/-- The conditional outcome mean of the contrast in one stratum. -/
def contrast {α : Type*} [Fintype α] (coeff m : α → ℝ) : ℝ :=
  ∑ a, coeff a * m a

/-- One stratum's contribution to the contrast influence-function variance. -/
noncomputable def varianceStratum {α : Type*} [Fintype α] (coeff e m v : α → ℝ) (center : ℝ) : ℝ :=
  residual coeff e v + (contrast coeff m - center) ^ 2

theorem residual_add {α : Type*} [Fintype α] (coeff e v₁ v₂ : α → ℝ) :
    residual coeff e (fun a => v₁ a + v₂ a) =
      residual coeff e v₁ + residual coeff e v₂ := by
  unfold residual
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun a _ => by ring)

theorem residual_average_swap {α δ : Type*} [Fintype α] [Fintype δ]
    (coeff e : α → ℝ) (w : δ → ℝ) (v : δ → α → ℝ) :
    residual coeff e (fun a => average w (fun d => v d a)) =
      average w (fun d => residual coeff e (v d)) := by
  unfold residual
  rw [average_swap]
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = (coeff a ^ 2 / e a) * average w (fun d => v d a) := by ring
    _ = _ := by
      rw [← average_scale]
      unfold average
      exact Finset.sum_congr rfl (fun d _ => by ring)

theorem contrast_average_swap {α δ : Type*} [Fintype α] [Fintype δ]
    (coeff : α → ℝ) (w : δ → ℝ) (m : δ → α → ℝ) :
    average w (fun d => contrast coeff (m d)) =
      contrast coeff (fun a => average w (fun d => m d a)) := by
  unfold contrast
  rw [average_swap]
  apply Finset.sum_congr rfl
  intro a _
  exact average_scale w (fun d => m d a) (coeff a)

/--
Finite version of (add-comparison) conditional on a single coarse stratum.
Treatment-independent addition enters as common e and the two conditional moment
relations. The center is the same on both sides.
-/
theorem add_stratum_identity {α δ : Type*} [Fintype α] [Fintype δ]
    (coeff e mc vc : α → ℝ) (w : δ → ℝ) (mf vf : δ → α → ℝ) (center : ℝ)
    (hw : ∑ d, w d = 1) (hm : ∀ a, average w (fun d => mf d a) = mc a)
    (hv : ∀ a, average w (fun d => vf d a + (mf d a - mc a) ^ 2) = vc a) :
    varianceStratum coeff e mc vc center -
        average w (fun d => varianceStratum coeff e (mf d) (vf d) center) =
      average w (fun d =>
        residual coeff e (fun a => (mf d a - mc a) ^ 2) -
          contrast coeff (fun a => mf d a - mc a) ^ 2) := by
  have hres : residual coeff e vc =
      average w (fun d => residual coeff e (vf d)) +
        average w (fun d => residual coeff e (fun a => (mf d a - mc a) ^ 2)) := by
    have hvc : vc = (fun a => average w (fun d => vf d a + (mf d a - mc a) ^ 2)) :=
      funext (fun a => (hv a).symm)
    rw [hvc, residual_average_swap]
    simp only [residual_add, average_add]
  have hmc : average w (fun d => contrast coeff (mf d)) = contrast coeff mc := by
    rw [contrast_average_swap, show (fun a => average w (fun d => mf d a)) = mc from funext hm]
  have hcontrast : ∀ d, contrast coeff (fun a => mf d a - mc a) =
      contrast coeff (mf d) - contrast coeff mc := by
    intro d
    simp only [contrast, mul_sub, Finset.sum_sub_distrib]
  change residual coeff e vc + (contrast coeff mc - center) ^ 2 -
      average w (fun d => residual coeff e (vf d) + (contrast coeff (mf d) - center) ^ 2) = _
  rw [average_add, hres,
    average_square_shift w (fun d => contrast coeff (mf d)) (contrast coeff mc) center hw hmc,
    average_sub]
  simp only [hcontrast]
  ring

theorem add_stratum_nonneg {α δ : Type*} [Fintype α] [Fintype δ]
    (coeff e mc vc : α → ℝ) (w : δ → ℝ) (mf vf : δ → α → ℝ) (center : ℝ)
    (hw : ∑ d, w d = 1) (hm : ∀ a, average w (fun d => mf d a) = mc a)
    (hv : ∀ a, average w (fun d => vf d a + (mf d a - mc a) ^ 2) = vc a)
    (he : ∀ a, 0 < e a) (he_sum : ∑ a, e a = 1) (hw_nonneg : ∀ d, 0 ≤ w d) :
    average w (fun d => varianceStratum coeff e (mf d) (vf d) center) ≤
      varianceStratum coeff e mc vc center := by
  apply sub_nonneg.mp
  rw [add_stratum_identity coeff e mc vc w mf vf center hw hm hv]
  apply average_nonneg hw_nonneg
  intro d
  simpa only [residual, contrast, mul_pow] using
    action_gap_nonneg e (fun a => coeff a * (mf d a - mc a)) he he_sum

/--
Finite version of (delete-comparison) conditional on a single coarse stratum.
Outcome-irrelevant deletion enters as common outcome mean and variance in all
fine substrata. Propensities may differ across substrata.
-/
theorem delete_stratum_identity {α δ : Type*} [Fintype α] [Fintype δ]
    (coeff ec m v : α → ℝ) (w : δ → ℝ) (ef : δ → α → ℝ) (center : ℝ)
    (hw : ∑ d, w d = 1) :
    average w (fun d => varianceStratum coeff (ef d) m v center) -
        varianceStratum coeff ec m v center =
      ∑ a, coeff a ^ 2 * v a * (average w (fun d => (ef d a)⁻¹) - (ec a)⁻¹) := by
  have hres : average w (fun d => residual coeff (ef d) v) =
      ∑ a, (coeff a ^ 2 * v a) * average w (fun d => (ef d a)⁻¹) := by
    unfold residual
    rw [average_swap]
    apply Finset.sum_congr rfl
    intro a _
    simp only [div_eq_mul_inv, average_scale]
  change average w (fun d => residual coeff (ef d) v + (contrast coeff m - center) ^ 2) -
      (residual coeff ec v + (contrast coeff m - center) ^ 2) = _
  rw [average_add, average_const, hw, one_mul, add_sub_add_right_eq_sub, hres]
  unfold residual
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [div_eq_mul_inv, mul_sub]

theorem delete_stratum_nonneg {α δ : Type*} [Fintype α] [Fintype δ]
    (coeff ec m v : α → ℝ) (w : δ → ℝ) (ef : δ → α → ℝ) (center : ℝ)
    (hw : ∑ d, w d = 1) (hw_nonneg : ∀ d, 0 ≤ w d)
    (hec : ∀ a, 0 < ec a) (hef : ∀ d a, 0 < ef d a)
    (he_mean : ∀ a, average w (fun d => ef d a) = ec a) (hv : ∀ a, 0 ≤ v a) :
    varianceStratum coeff ec m v center ≤
      average w (fun d => varianceStratum coeff (ef d) m v center) := by
  apply sub_nonneg.mp
  rw [delete_stratum_identity coeff ec m v w ef center hw]
  apply Finset.sum_nonneg
  intro a _
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (hv a))
    (reciprocal_gap_nonneg w (fun d => ef d a) (ec a)
      (fun d => hef d a) (hec a) hw (he_mean a) hw_nonneg)


/-- Exact nonnegative-square form of the deletion gap. Unlike an unweighted
inverse-propensity average, this preserves the outcome variance factor inside
the expectation when the finite identity is extended to integrable models. -/
theorem delete_stratum_square_identity {α δ : Type*} [Fintype α] [Fintype δ]
    (coeff ec m v : α → ℝ) (w : δ → ℝ) (ef : δ → α → ℝ) (center : ℝ)
    (hw : ∑ d, w d = 1) (hec : ∀ a, 0 < ec a) (hef : ∀ d a, 0 < ef d a)
    (he_mean : ∀ a, average w (fun d => ef d a) = ec a) :
    average w (fun d => varianceStratum coeff (ef d) m v center) -
        varianceStratum coeff ec m v center =
      average w (fun d => ∑ a, coeff a ^ 2 * v a *
        ((ef d a - ec a) ^ 2 / (ef d a * ec a ^ 2))) := by
  rw [delete_stratum_identity coeff ec m v w ef center hw, average_swap]
  apply Finset.sum_congr rfl
  intro a _
  rw [reciprocal_gap_identity w (fun d => ef d a) (ec a)
    (fun d => hef d a) (hec a) hw (he_mean a), average_scale]

/-- A strictly varying propensity on positive conditional mass yields a strict
deletion improvement when its action has positive outcome variance and a
nonzero contrast coefficient. -/
theorem delete_stratum_strict {α δ : Type*} [Fintype α] [Fintype δ]
    (coeff ec m v : α → ℝ) (w : δ → ℝ) (ef : δ → α → ℝ) (center : ℝ)
    (hw : ∑ d, w d = 1) (hw_nonneg : ∀ d, 0 ≤ w d)
    (hec : ∀ a, 0 < ec a) (hef : ∀ d a, 0 < ef d a)
    (he_mean : ∀ a, average w (fun d => ef d a) = ec a) (hv : ∀ a, 0 ≤ v a)
    (a : α) (d : δ) (hcoeff : coeff a ≠ 0) (hva : 0 < v a)
    (hwd : 0 < w d) (hprop : ef d a ≠ ec a) :
    varianceStratum coeff ec m v center <
      average w (fun d => varianceStratum coeff (ef d) m v center) := by
  apply sub_pos.mp
  rw [delete_stratum_identity coeff ec m v w ef center hw]
  apply Finset.sum_pos'
  · intro b _
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hv b))
      (reciprocal_gap_nonneg w (fun d => ef d b) (ec b)
        (fun d => hef d b) (hec b) hw (he_mean b) hw_nonneg)
  · exact ⟨a, Finset.mem_univ a,
      mul_pos (mul_pos (sq_pos_of_ne_zero hcoeff) hva)
        (reciprocal_gap_pos w (fun j => ef j a) (ec a)
          (fun j => hef j a) (hec a) hw (he_mean a) hw_nonneg d hwd hprop)⟩

#print axioms action_gap_nonneg
#print axioms reciprocal_gap_pos
#print axioms add_stratum_identity
#print axioms add_stratum_nonneg
#print axioms delete_stratum_identity
#print axioms delete_stratum_nonneg
#print axioms delete_stratum_square_identity
#print axioms delete_stratum_strict

end NPAdjustment
