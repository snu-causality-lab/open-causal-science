import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.AdditionFromConditionalIndependence
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.DeletionFromConditionalIndependence
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.EquivalentAdjustmentInfluence
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointRealizedRawMoments

/-! The three moves use the actual finite joint-action influence-function
variance, with observational action moments for each adjustment set. -/

namespace NPAdjustment.JointVarianceMoves

open MeasureTheory Filter ProbabilityTheory

variable {Ω T : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace T] [Fintype T]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def propensity (μ : Measure Ω) (treatment : Ω → T) (m : MeasurableSpace Ω)
    (a : T) : Ω → ℝ :=
  μ[eventOne (treatment ⁻¹' {a}) | m]

structure Conditioning (Ω : Type*) where
  sigma : MeasurableSpace Ω

structure Moments (μ : Measure Ω) [IsProbabilityMeasure μ]
    (treatment : Ω → T) (y : Ω → ℝ) (m : Conditioning Ω) where
  regression : T → Ω → ℝ
  residualVariance : T → Ω → ℝ
  regMeas : ∀ a, Measurable[m.sigma] (regression a)
  regSquare : ∀ a, MemLp (regression a) 2 μ
  varMeas : ∀ a, Measurable[m.sigma] (residualVariance a)
  varNonneg : ∀ a, 0 ≤ᵐ[μ] residualVariance a
  positive : ∀ a, ∀ᵐ x ∂μ, 0 < propensity μ treatment m.sigma a x
  weightedFinite : ∀ a, Integrable (fun x => residualVariance a x / propensity μ treatment m.sigma a x) μ
  first : ∀ a, μ[(treatment ⁻¹' {a}).indicator y | m.sigma] =ᵐ[μ]
    propensity μ treatment m.sigma a * regression a
  second : ∀ a, μ[(treatment ⁻¹' {a}).indicator (y ^ 2) | m.sigma] =ᵐ[μ]
    propensity μ treatment m.sigma a * (residualVariance a + regression a ^ 2)

noncomputable def Moments.score {treatment : Ω → T} {y : Ω → ℝ} {m : Conditioning Ω}
    (moments : Moments μ treatment y m) (coeff : T → ℝ) : Ω → ℝ :=
  adjustmentContrastInfluence μ coeff treatment (propensity μ treatment m.sigma) moments.regression y

noncomputable def Moments.loss {treatment : Ω → T} {y : Ω → ℝ} {m : Conditioning Ω}
    (moments : Moments μ treatment y m) (coeff : T → ℝ) : ℝ :=
  variance (moments.score coeff) μ

section
variable {C D : Type*} [mC : MeasurableSpace C] [mD : MeasurableSpace D]
  [StandardBorelSpace Ω] [StandardBorelSpace T] [Nonempty T] [MeasurableSingletonClass T]
  [StandardBorelSpace D] [Nonempty D]

theorem add_covariates {treatment : Ω → T} {y : Ω → ℝ} {c : Ω → C} {d : Ω → D}
    (ht : Measurable treatment) (hc : Measurable c) (hd : Measurable d) (hy : MemLp y 2 μ)
    (ci : CondIndepFun (mC.comap c) hc.comap_le d treatment μ)
    (coarse : Moments μ treatment y ⟨mC.comap c⟩)
    (fine : Moments μ treatment y ⟨(mC.prod mD).comap fun x => (c x, d x)⟩) (coeff : T → ℝ) :
    fine.loss coeff ≤ coarse.loss coeff := by
  have same := common_propensity_of_condIndep ht hc hd ci
  have hFine (a : T) : Integrable (fun x => fine.residualVariance a x /
      propensity μ treatment (mC.comap c) a x) μ := by
    apply (fine.weightedFinite a).congr
    filter_upwards [same a] with x hx
    change fine.residualVariance a x /
        μ[eventOne (treatment ⁻¹' {a}) | (mC.prod mD).comap (fun x => (c x, d x))] x =
      fine.residualVariance a x / μ[eventOne (treatment ⁻¹' {a}) | mC.comap c] x
    exact congrArg (fun e => fine.residualVariance a x / e) hx
  have hVar : ∀ a, AEStronglyMeasurable (fine.residualVariance a) μ :=
    fun a => ((fine.varMeas a).mono (hc.prodMk hd).comap_le le_rfl).aestronglyMeasurable
  have comparison := addition_variance_of_condIndep treatment c d ht hc hd ci coeff
    fine.regression coarse.regression fine.residualVariance coarse.residualVariance y
    coarse.positive hy fine.regSquare coarse.regSquare fine.regMeas coarse.regMeas hVar
    hFine coarse.weightedFinite fine.first coarse.first fine.second coarse.second
  dsimp only at comparison
  apply sub_nonneg.mp
  change 0 ≤ variance _ μ - variance _ μ
  exact comparison.1.symm ▸ comparison.2

/-- Conditional moments evaluated at each unit's observed treatment. -/
structure RealizedMoments {treatment : Ω → T} {y : Ω → ℝ} {c : Ω → C}
    (moments : Moments μ treatment y ⟨mC.comap c⟩) : Prop where
  first : μ[y | MeasurableSpace.comap (fun x => (treatment x, c x)) inferInstance] =ᵐ[μ]
    fun x => moments.regression (treatment x) x
  second : μ[y ^ 2 | MeasurableSpace.comap (fun x => (treatment x, c x)) inferInstance] =ᵐ[μ]
    fun x => moments.residualVariance (treatment x) x + moments.regression (treatment x) x ^ 2

omit [StandardBorelSpace Ω] [StandardBorelSpace T] [Nonempty T]
  [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D] in
theorem Moments.realized {treatment : Ω → T} {y : Ω → ℝ} {c : Ω → C}
    (ht : Measurable treatment) (hc : Measurable c) (hy : MemLp y 2 μ)
    (moments : Moments μ treatment y ⟨mC.comap c⟩) : RealizedMoments moments := by
  have propSum : ∀ᵐ x ∂μ, ∑ a, propensity μ treatment (mC.comap c) a x = 1 :=
    finite_propensity_sum_one hc.comap_le ht
  have varInt (a : T) : Integrable (moments.residualVariance a) μ := by
    apply (moments.weightedFinite a).mono'
      ((moments.varMeas a).mono hc.comap_le le_rfl).aestronglyMeasurable
    filter_upwards [moments.varNonneg a, ae_all_iff.2 moments.positive, propSum] with x hx hp hs
    have leOne : propensity μ treatment (mC.comap c) a x ≤ 1 := by
      rw [← hs]
      exact Finset.single_le_sum (fun b _ => (hp b).le) (Finset.mem_univ a)
    rw [Real.norm_eq_abs, abs_of_nonneg hx, le_div_iff₀ (hp a)]
    exact mul_le_of_le_one_right hx leOne
  exact ⟨joint_raw_moment_of_action_rows ht hc (hy.integrable (by norm_num)) moments.regMeas
      (fun a => (moments.regSquare a).integrable (by norm_num)) moments.first,
    joint_raw_moment_of_action_rows ht hc hy.integrable_sq
      (fun a => (moments.varMeas a).add ((moments.regMeas a).pow_const 2))
      (fun a => (varInt a).add (moments.regSquare a).integrable_sq) moments.second⟩

omit [StandardBorelSpace T] [Nonempty T] in
theorem remove_covariates {treatment : Ω → T} {y : Ω → ℝ} {c : Ω → C} {d : Ω → D}
    (ht : Measurable treatment) (hc : Measurable c) (hd : Measurable d) (hym : Measurable y)
    (hy : MemLp y 2 μ)
    (ci : CondIndepFun (MeasurableSpace.comap (fun x => (treatment x, c x)) inferInstance)
      (ht.prodMk hc).comap_le d y μ)
    (coarse : Moments μ treatment y ⟨mC.comap c⟩)
    (fine : Moments μ treatment y ⟨(mC.prod mD).comap fun x => (c x, d x)⟩)
    (actual : RealizedMoments coarse) (coeff : T → ℝ) :
    coarse.loss coeff ≤ fine.loss coeff := by
  let MF : Conditioning Ω := ⟨(mC.prod mD).comap (fun x => (c x, d x))⟩
  let MC : Conditioning Ω := ⟨mC.comap c⟩
  have lower : MC.sigma ≤ mΩ := hc.comap_le
  have lowInt (a : T) : Integrable (coarse.regression a) μ :=
    (coarse.regSquare a).integrable (by norm_num)
  have hLaw := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hym hd (ht.prodMk hc)).mp ci
  have meanRows := fun a => deletion_raw_moments_of_same_condDistrib
    treatment c d y ht hc hd hym.aemeasurable id stronglyMeasurable_id
    (hy.integrable (by norm_num)) coarse.regression coarse.regMeas lowInt actual.first hLaw a
  have sameReg (a : T) : fine.regression a =ᵐ[μ] coarse.regression a := by
    have sameRaw := (fine.first a).symm.trans (meanRows a).1
    filter_upwards [sameRaw, fine.positive a] with x hx hp
    exact mul_left_cancel₀ (ne_of_gt hp) hx
  have propSum : ∀ᵐ x ∂μ, ∑ a, propensity μ treatment MC.sigma a x = 1 :=
    finite_propensity_sum_one lower ht
  have varInt (a : T) : Integrable (coarse.residualVariance a) μ := by
    apply (coarse.weightedFinite a).mono' ((coarse.varMeas a).mono lower le_rfl).aestronglyMeasurable
    filter_upwards [coarse.varNonneg a, ae_all_iff.2 coarse.positive, propSum] with x hx hp hs
    have leOne : propensity μ treatment MC.sigma a x ≤ 1 := by
      rw [← hs]
      exact Finset.single_le_sum (fun b _ => (hp b).le) (Finset.mem_univ a)
    rw [Real.norm_eq_abs, abs_of_nonneg hx, le_div_iff₀ (hp a)]
    exact mul_le_of_le_one_right hx leOne
  have secondRows := fun a => deletion_raw_moments_of_same_condDistrib
    treatment c d y ht hc hd hym.aemeasurable (fun r => r ^ 2)
    (continuous_id.pow 2).stronglyMeasurable hy.integrable_sq
    (fun a => coarse.residualVariance a + coarse.regression a ^ 2)
    (fun a => (coarse.varMeas a).add ((coarse.regMeas a).pow_const 2))
    (fun a => (varInt a).add (coarse.regSquare a).integrable_sq) actual.second hLaw a
  have sameVar (a : T) : fine.residualVariance a =ᵐ[μ] coarse.residualVariance a := by
    have sameRaw := (fine.second a).symm.trans (secondRows a).1
    filter_upwards [sameRaw, fine.positive a, sameReg a] with x hx hp hr
    change propensity μ treatment MF.sigma a x * (fine.residualVariance a x + fine.regression a x ^ 2) =
      propensity μ treatment MF.sigma a x * (coarse.residualVariance a x + coarse.regression a x ^ 2) at hx
    rw [hr] at hx
    exact add_right_cancel (mul_left_cancel₀ (ne_of_gt hp) hx)
  have fineWeight (a : T) :
      Integrable (fun x => coarse.residualVariance a x / propensity μ treatment MF.sigma a x) μ := by
    apply (fine.weightedFinite a).congr
    filter_upwards [sameVar a] with x hx
    rw [hx]
  have comparison := deletion_variance_of_condIndep treatment c d y ht hc hd hym ci coeff
    coarse.regression coarse.residualVariance hy coarse.regSquare coarse.regMeas coarse.varMeas
    coarse.varNonneg actual.first actual.second fine.positive coarse.positive fineWeight coarse.weightedFinite
  have scoreEq : fine.score coeff =ᵐ[μ]
      adjustmentContrastInfluence μ coeff treatment (propensity μ treatment MF.sigma) coarse.regression y := by
    have cent : contrastRegression coeff fine.regression =ᵐ[μ] contrastRegression coeff coarse.regression := by
      filter_upwards [ae_all_iff.2 sameReg] with x hx
      exact Finset.sum_congr rfl (fun a _ => by rw [hx a])
    have integralEq := integral_congr_ae cent
    filter_upwards [ae_all_iff.2 sameReg, cent] with x hx hg
    unfold Moments.score adjustmentContrastInfluence
    simp only [Pi.add_apply, hg, integralEq]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    change coeff a * ((treatment ⁻¹' {a}).indicator (y - fine.regression a) x /
        propensity μ treatment MF.sigma a x) =
      coeff a * ((treatment ⁻¹' {a}).indicator (y - coarse.regression a) x /
        propensity μ treatment MF.sigma a x)
    by_cases ha : x ∈ treatment ⁻¹' {a}
    · simp only [Set.indicator_of_mem ha, Pi.sub_apply, hx a]
    · simp only [Set.indicator_of_notMem ha]
  dsimp only at comparison
  unfold Moments.loss
  rw [variance_congr scoreEq]
  apply sub_nonneg.mp
  change 0 ≤ variance _ μ - variance _ μ
  exact comparison.1.symm ▸ comparison.2

end
end NPAdjustment.JointVarianceMoves

#print axioms NPAdjustment.JointVarianceMoves.add_covariates

#print axioms NPAdjustment.JointVarianceMoves.remove_covariates
#print axioms NPAdjustment.JointVarianceMoves.Moments.realized
