import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite, strictly positive laws and expectations conditional on a history. -/
namespace SequentialAdjustment

open scoped BigOperators

structure Law (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  positive : ∀ x, 0 < mass x
  total : ∑ x, mass x = 1

abbrev History (Ω : Type*) := Setoid Ω

namespace History

variable {Ω : Type*}

def Refines (H K : History Ω) : Prop :=
  ∀ ⦃x y⦄, H.r x y → K.r x y

def Constant (H : History Ω) {β : Type*} (f : Ω → β) : Prop :=
  ∀ ⦃x y⦄, H.r x y → f x = f y

@[instance_reducible] def observe {β : Type*} (f : Ω → β) : History Ω where
  r x y := f x = f y
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

@[instance_reducible] def both (H K : History Ω) : History Ω where
  r x y := H.r x y ∧ K.r x y
  iseqv := ⟨fun x => ⟨H.iseqv.refl x, K.iseqv.refl x⟩,
    fun h => ⟨H.iseqv.symm h.1, K.iseqv.symm h.2⟩,
    fun h k => ⟨H.iseqv.trans h.1 k.1, K.iseqv.trans h.2 k.2⟩⟩

theorem refines_refl (H : History Ω) : H.Refines H := fun {_ _} h => h

theorem Refines.trans {H K L : History Ω} (h : H.Refines K) (k : K.Refines L) :
    H.Refines L := fun {_ _} hr => k (h hr)

theorem both_left (H K : History Ω) : (H.both K).Refines H := fun {_ _} h => h.1

theorem both_right (H K : History Ω) : (H.both K).Refines K := fun {_ _} h => h.2

theorem Constant.refine {H K : History Ω} {β : Type*} {f : Ω → β}
    (hf : K.Constant f) (h : H.Refines K) : H.Constant f := fun {_ _} hxy => hf (h hxy)

theorem Constant.mul {H : History Ω} {f g : Ω → ℝ} (hf : H.Constant f)
    (hg : H.Constant g) : H.Constant (fun x => f x * g x) :=
  fun {_ _} h => congrArg₂ (· * ·) (hf h) (hg h)

theorem Constant.sub {H : History Ω} {f g : Ω → ℝ} (hf : H.Constant f)
    (hg : H.Constant g) : H.Constant (fun x => f x - g x) :=
  fun {_ _} h => congrArg₂ (· - ·) (hf h) (hg h)

theorem Constant.const (H : History Ω) (c : ℝ) : H.Constant (fun _ => c) :=
  fun {_ _} _ => rfl

end History

namespace Law

variable {Ω : Type*} [Fintype Ω] (P : Law Ω)

noncomputable def expect (f : Ω → ℝ) : ℝ := ∑ x, P.mass x * f x

theorem expect_add (f g : Ω → ℝ) :
    P.expect (fun x => f x + g x) = P.expect f + P.expect g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

theorem expect_sub (f g : Ω → ℝ) :
    P.expect (fun x => f x - g x) = P.expect f - P.expect g := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_scale (c : ℝ) (f : Ω → ℝ) :
    P.expect (fun x => c * f x) = c * P.expect f := by
  simp only [expect, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem expect_const (c : ℝ) : P.expect (fun _ => c) = c := by
  rw [expect, ← Finset.sum_mul, P.total, one_mul]

theorem expect_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    P.expect (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, P.expect (f i) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem expect_nonneg {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.expect f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (P.positive x).le (h x)

theorem expect_pos {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) (w : Ω) (hw : 0 < f w) :
    0 < P.expect f := by
  have hterm : 0 < P.mass w * f w := mul_pos (P.positive w) hw
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun x => P.mass x * f x)
      (fun x _ => mul_nonneg (P.positive x).le (h x)) (Finset.mem_univ w))

noncomputable def event (e : Ω → Prop) (x : Ω) : ℝ := by
  classical
  exact if e x then 1 else 0

noncomputable def fibreMass (H : History Ω) (x : Ω) : ℝ := by
  classical
  exact ∑ y, if H.r x y then P.mass y else 0

theorem fibreMass_pos (H : History Ω) (x : Ω) : 0 < P.fibreMass H x := by
  classical
  have hx : P.mass x = (if H.r x x then P.mass x else 0) :=
    (ite_eq_left (H.iseqv.refl x)).symm
  rw [fibreMass]
  exact (P.positive x).trans_le (hx.trans_le
    (Finset.single_le_sum (f := fun y => if H.r x y then P.mass y else 0)
      (fun y _ => by split <;> simp [le_of_lt (P.positive y)]) (Finset.mem_univ x)))

omit [Fintype Ω] in
theorem fibre_iff {H : History Ω} {x y : Ω} (h : H.r x y) (z : Ω) :
    H.r x z ↔ H.r y z :=
  ⟨H.iseqv.trans (H.iseqv.symm h), H.iseqv.trans h⟩

theorem fibreMass_congr {H : History Ω} {x y : Ω} (h : H.r x y) :
    P.fibreMass H x = P.fibreMass H y := by
  classical
  simp only [fibreMass, fibre_iff h]

noncomputable def condMean (H : History Ω) (f : Ω → ℝ) (x : Ω) : ℝ := by
  classical
  exact (∑ y, if H.r x y then P.mass y * f y else 0) / P.fibreMass H x

theorem condMean_constant (H : History Ω) (f : Ω → ℝ) : H.Constant (P.condMean H f) := by
  classical
  intro x y h
  simp only [condMean, P.fibreMass_congr h, fibre_iff h]

theorem condMean_of_constant {H : History Ω} {f : Ω → ℝ} (h : H.Constant f) :
    P.condMean H f = f := by
  classical
  funext x
  have hs : (∑ y, if H.r x y then P.mass y * f y else 0) = P.fibreMass H x * f x := by
    rw [fibreMass, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hxy : H.r x y
    · simp [hxy, h hxy]
    · simp [hxy]
  rw [condMean, hs]
  exact mul_div_cancel_left₀ _ (P.fibreMass_pos H x).ne'

theorem condMean_add (H : History Ω) (f g : Ω → ℝ) (x : Ω) :
    P.condMean H (fun y => f y + g y) x = P.condMean H f x + P.condMean H g x := by
  classical
  simp only [condMean]
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : H.r x y <;> simp [h, mul_add]

theorem condMean_sub (H : History Ω) (f g : Ω → ℝ) (x : Ω) :
    P.condMean H (fun y => f y - g y) x =
      P.condMean H f x - P.condMean H g x := by
  classical
  simp only [condMean]
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : H.r x y <;> simp [h, mul_sub]

theorem condMean_congr_on {H : History Ω} {f g : Ω → ℝ} {x : Ω}
    (h : ∀ y, H.r x y → f y = g y) : P.condMean H f x = P.condMean H g x := by
  classical
  unfold condMean
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  by_cases hxy : H.r x y
  · simp [hxy, h y hxy]
  · simp [hxy]

theorem condMean_mul_of_constant {H : History Ω} {f g : Ω → ℝ} (hg : H.Constant g) (x : Ω) :
    P.condMean H (fun y => g y * f y) x = g x * P.condMean H f x := by
  classical
  unfold condMean
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  by_cases hxy : H.r x y
  · simp only [ite_eq_left hxy, hg hxy]
    ring
  · simp [hxy]

/-- Conditional expectation tests against every function that is constant on the strata. -/
theorem expect_mul_condMean {H : History Ω} {f g : Ω → ℝ} (hg : H.Constant g) :
    P.expect (fun x => g x * P.condMean H f x) = P.expect (fun x => g x * f x) := by
  classical
  simp only [expect, condMean, Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = ∑ x, (if H.r y x then P.mass x else 0) *
        (g y * (P.mass y * f y) / P.fibreMass H y) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : H.r x y
      · simp only [ite_eq_left h, ite_eq_left (H.iseqv.symm h), hg h, P.fibreMass_congr h]
        ring
      · simp [h, show ¬ H.r y x from fun h' => h (H.iseqv.symm h')]
    _ = _ := by
      rw [← Finset.sum_mul]
      change P.fibreMass H y * _ = _
      field_simp [(P.fibreMass_pos H y).ne']

theorem condMean_eq_of_tests {H : History Ω} {f b : Ω → ℝ} (hb : H.Constant b)
    (test : ∀ g : Ω → ℝ, H.Constant g →
      P.expect (fun x => g x * f x) = P.expect (fun x => g x * b x)) :
    P.condMean H f = b := by
  classical
  have hdiff : H.Constant (fun x => P.condMean H f x - b x) :=
    (P.condMean_constant H f).sub hb
  have hz : P.expect (fun x => (P.condMean H f x - b x)^2) = 0 := by
    have h := (P.expect_mul_condMean hdiff).trans (test _ hdiff)
    rw [← sub_eq_zero, ← P.expect_sub] at h
    rw [← h]
    congr 1
    funext x
    ring
  funext x
  by_contra h
  exact (ne_of_gt (P.expect_pos (fun y => sq_nonneg (P.condMean H f y - b y)) x
    (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))) hz

theorem condMean_tower {H K : History Ω} (h : K.Refines H) (f : Ω → ℝ) :
    P.condMean H (P.condMean K f) = P.condMean H f :=
  P.condMean_eq_of_tests (P.condMean_constant H f) fun _ hg =>
    (P.expect_mul_condMean (hg.refine h)).trans (P.expect_mul_condMean hg).symm

noncomputable def propensity {α : Type*} (H : History Ω) (A : Ω → α) (a : α) : Ω → ℝ :=
  P.condMean H (event fun x => A x = a)

theorem propensity_pos {α : Type*} (H : History Ω) (A : Ω → α) (a : α) (x : Ω)
    (support : ∃ y, H.r x y ∧ A y = a) : 0 < P.propensity H A a x := by
  classical
  obtain ⟨y, hh, ha⟩ := support
  unfold propensity condMean
  have hy : P.mass y = (if H.r x y then P.mass y * event (fun z => A z = a) y else 0) := by
    simp [hh, ha, event]
  exact div_pos ((P.positive y).trans_le (hy.trans_le
    (Finset.single_le_sum (f := fun y => if H.r x y then
      P.mass y * event (fun z => A z = a) y else 0)
      (fun z _ => by
        by_cases hh' : H.r x z
        · by_cases hz : A z = a <;> simp [hh', event, hz, (P.positive z).le]
        · simp [hh'])
      (Finset.mem_univ y)))) (P.fibreMass_pos H x)

end Law
end SequentialAdjustment
