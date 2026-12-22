import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointFiniteMeasure
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointVarianceMoves

namespace NPAdjustment.JointFiniteMeasure

open MeasureTheory ProbabilityTheory Filter
open NPAdjustment.JointVarianceMoves (Moments Conditioning)
open scoped BigOperators

variable {Ω A S : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype A] [MeasurableSpace A]
  [MeasurableSingletonClass A] [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem action_raw_eq (mass : Mass Ω) (act : Ω → A) (z : Ω → S)
    (raw : Ω → ℝ) (a : A) (s : S) :
    stratumSum mass z ((act ⁻¹' {a}).indicator raw) s =
      ∑ u, if act u = a ∧ z u = s then mass.prob u * raw u else 0 := by
  unfold stratumSum
  apply Finset.sum_congr rfl
  intro u _
  by_cases ha : act u = a <;> by_cases hz : z u = s <;>
    simp [ha, hz]

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem propensity_eq (mass : Mass Ω) (act : Ω → A) (z : Ω → S) (a : A) :
    JointVarianceMoves.propensity mass.measure act (MeasurableSpace.comap z inferInstance) a =ᵐ[mass.measure]
      fun u => JointFiniteProxy.propensity mass.prob act z a (z u) := by
  unfold JointVarianceMoves.propensity
  refine (condExp_eq_stratumMean mass z (eventOne (act ⁻¹' {a}))).trans ?_
  apply Eventually.of_forall
  intro u
  unfold stratumMean eventOne JointFiniteProxy.propensity JointFiniteProxy.cellMass
  dsimp only
  rw [action_raw_eq]
  simp [stratumMass]

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype A] [MeasurableSpace A]
  [MeasurableSingletonClass A] [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem product_regression (mass : Mass Ω) (act : Ω → A) (z : Ω → S)
    (y : Ω → ℝ) (a : A) (u : Ω)
    (good : 0 < JointFiniteProxy.cellMass mass.prob act z a (z u)) :
    stratumMean mass z ((act ⁻¹' {a}).indicator y) (z u) =
      JointFiniteProxy.propensity mass.prob act z a (z u) *
        JointFiniteProxy.regression mass.prob act z y a (z u) := by
  unfold stratumMean JointFiniteProxy.regression JointFiniteProxy.propensity
  rw [action_raw_eq]
  change _ / stratumMass mass z (z u) = _ / stratumMass mass z (z u) * _
  generalize hN : (∑ v, if act v = a ∧ z v = z u then mass.prob v * y v else 0) = num
  generalize hC : JointFiniteProxy.cellMass mass.prob act z a (z u) = cell at good ⊢
  by_cases dz : stratumMass mass z (z u) = 0
  · simp [dz]
  · field_simp

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- Conditional moments and exact summation give the same actual
adjustment influence variance on each positive finite witness law. -/
theorem variance_of_pmf_is_adjustmentVariance (mass : Mass Ω)
    (act : Ω → A) (z : Ω → S) (y : Ω → ℝ) (coeff : A → ℝ)
    (good : ∀ a u, 0 < JointFiniteProxy.cellMass mass.prob act z a (z u))
    (moments : Moments mass.measure act y ⟨MeasurableSpace.comap z inferInstance⟩) :
    moments.loss coeff = JointFiniteProxy.adjustmentVariance mass.prob act z coeff y := by
  classical
  let e := fun a u => JointFiniteProxy.propensity mass.prob act z a (z u)
  let reg := fun a u => JointFiniteProxy.regression mass.prob act z y a (z u)
  have eqE (a : A) := propensity_eq mass act z a
  have eqReg (a : A) : moments.regression a =ᵐ[mass.measure] reg a := by
    have raw := condExp_eq_stratumMean mass z ((act ⁻¹' {a}).indicator y)
    have relation := (moments.first a).symm.trans raw
    filter_upwards [relation, eqE a, moments.positive a] with u rawEq propEq pos
    change JointVarianceMoves.propensity mass.measure act (MeasurableSpace.comap z inferInstance) a u *
      moments.regression a u = _ at rawEq
    rw [product_regression mass act z y a u (good a u), ← propEq] at rawEq
    exact mul_left_cancel₀ (ne_of_gt pos) rawEq
  have cent : contrastRegression coeff moments.regression =ᵐ[mass.measure] contrastRegression coeff reg := by
    filter_upwards [ae_all_iff.2 eqReg] with u agree
    exact Finset.sum_congr rfl (fun a _ => by rw [agree a])
  have centInt := integral_congr_ae cent
  have same : moments.score coeff =ᵐ[mass.measure]
      JointFiniteProxy.adjustmentScore mass.prob act z coeff y := by
    filter_upwards [ae_all_iff.2 eqE, ae_all_iff.2 eqReg, cent] with u ep mp cp
    simp only [Moments.score, adjustmentContrastInfluence, Pi.add_apply, cp, centInt]
    unfold JointFiniteProxy.adjustmentScore contrastRegression
    rw [integral_eq_sum]
    have residual : (∑ a, coeff a * (actionResidual (act ⁻¹' {a})
        (JointVarianceMoves.propensity mass.measure act (MeasurableSpace.comap z inferInstance) a)
          y (moments.regression a)) u) =
        ∑ a, coeff a * (if act u = a then (y u - reg a u) / e a u else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases selected : act u = a <;>
        simp [actionResidual, selected, Pi.sub_apply, ep a, mp a, e]
    rw [residual]
    unfold JointFiniteProxy.meanFromRegression
    change _ = ∑ a, coeff a * ((if act u = a then (y u - reg a u) / e a u else 0) +
      reg a u - ∑ v, mass.prob v * reg a v)
    have meanSwap : (∑ x, mass.prob x * ∑ a, coeff a * reg a x) =
        ∑ a, coeff a * ∑ x, mass.prob x * reg a x := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset Ω)) (t := (Finset.univ : Finset A))]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro v _
      ring
    rw [meanSwap]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  unfold Moments.loss
  rw [variance_congr same, variance_eq_sum]
  rfl

/-- Every finite law with positive action mass on its covariate support
supplies the common model's ordinary conditional moments. -/
noncomputable def momentsOfPositiveCells (mass : Mass Ω)
    (act : Ω → A) (z : Ω → S) (y : Ω → ℝ)
    (good : ∀ a u, 0 < JointFiniteProxy.cellMass mass.prob act z a (z u)) :
    Moments mass.measure act y ⟨MeasurableSpace.comap z inferInstance⟩ := by
  let m := JointFiniteProxy.regression mass.prob act z y
  let second := JointFiniteProxy.regression mass.prob act z (y ^ 2)
  let r := fun a s => second a s - m a s ^ 2
  have squared (a : A) (u : Ω) :
      r a (z u) = (∑ v, if act v = a ∧ z v = z u then mass.prob v * (y v - m a (z u)) ^ 2 else 0) /
        JointFiniteProxy.cellMass mass.prob act z a (z u) := by
    let sel := fun v => act v = a ∧ z v = z u
    let q := fun v => if sel v then mass.prob v else 0
    let b := m a (z u)
    let cell := JointFiniteProxy.cellMass mass.prob act z a (z u)
    have cellNZ : cell ≠ 0 := ne_of_gt (good a u)
    have cellSum : (∑ v, q v) = cell := rfl
    have meanSum : (∑ v, q v * y v) = cell * b := by
      change (∑ v, q v * y v) = cell * (_ / cell)
      have convertSum : (∑ v, q v * y v) = (∑ v, if sel v then mass.prob v * y v else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : sel v <;> simp [q, hv]
      rw [convertSum]
      field_simp [cellNZ]
      rfl
    have sqEqual : (∑ v, q v * y v ^ 2) = cell * second a (z u) := by
      change (∑ v, q v * y v ^ 2) = cell * (_ / cell)
      have convertSum : (∑ v, q v * y v ^ 2) = (∑ v, if sel v then mass.prob v * y v ^ 2 else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : sel v <;> simp [q, hv]
      rw [convertSum]
      field_simp [cellNZ]
      rfl
    have expansion : (∑ v, if sel v then mass.prob v * (y v - b) ^ 2 else 0) =
        (∑ v, q v * y v ^ 2) - (∑ v, q v * y v) * (2 * b) + (∑ v, q v) * b ^ 2 := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : sel v
      · simp only [q, ite_eq_left hv]
        ring
      · simp [q, hv]
    change second a (z u) - b ^ 2 = (∑ v, if sel v then mass.prob v * (y v - b) ^ 2 else 0) / cell
    rw [expansion, cellSum, meanSum, sqEqual]
    exact (eq_div_iff (ne_of_gt (good a u))).mpr (by ring)
  have den_pos (a : A) (u : Ω) : 0 < stratumMass mass z (z u) := by
    apply lt_of_lt_of_le (good a u)
    apply Finset.sum_le_sum
    intro v _
    by_cases hv : act v = a <;> by_cases hz : z v = z u <;> simp [hv, hz, (mass.positive v).le]
  refine ⟨fun a => m a ∘ z, fun a => r a ∘ z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact (measurable_of_countable (m a)).comp (comap_measurable z)
  · intro a
    exact finite_square mass _
  · intro a
    exact (measurable_of_countable (r a)).comp (comap_measurable z)
  · intro a
    apply Eventually.of_forall
    intro u
    change 0 ≤ r a (z u)
    rw [squared]
    apply div_nonneg _ (good a u).le
    apply Finset.sum_nonneg
    intro v _
    by_cases hv : act v = a ∧ z v = z u
    · simpa [hv] using mul_nonneg (mass.positive v).le (sq_nonneg (y v - m a (z u)))
    · simp [hv]
  · intro a
    filter_upwards [propensity_eq mass act z a] with u h
    exact h.symm ▸ div_pos (good a u) (den_pos a u)
  · intro a
    exact Integrable.of_finite
  · intro a
    have raw := condExp_eq_stratumMean mass z ((act ⁻¹' {a}).indicator y)
    filter_upwards [raw, propensity_eq mass act z a] with u h e
    exact h.trans ((product_regression mass act z y a u (good a u)).trans
      (congrArg (fun p => p * m a (z u)) e.symm))
  · intro a
    have raw := condExp_eq_stratumMean mass z ((act ⁻¹' {a}).indicator (y ^ 2))
    filter_upwards [raw, propensity_eq mass act z a] with u h e
    exact h.trans ((product_regression mass act z (y ^ 2) a u (good a u)).trans (by
      change _ = JointVarianceMoves.propensity mass.measure act (MeasurableSpace.comap z inferInstance) a u *
        (r a (z u) + m a (z u) ^ 2)
      rw [show r a (z u) + m a (z u) ^ 2 = second a (z u) from sub_add_cancel _ _]
      exact congrArg (fun p => p * second a (z u)) e.symm))

end NPAdjustment.JointFiniteMeasure

#print axioms NPAdjustment.JointFiniteMeasure.variance_of_pmf_is_adjustmentVariance
#print axioms NPAdjustment.JointFiniteMeasure.momentsOfPositiveCells
