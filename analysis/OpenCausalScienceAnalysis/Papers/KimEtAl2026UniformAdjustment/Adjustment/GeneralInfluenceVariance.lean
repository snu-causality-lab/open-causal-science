import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.GeneralAddition

namespace NPAdjustment

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal BigOperators

section
variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The observed action contributes this residual to its adjustment influence
function, with zero residual on the other actions. -/
noncomputable def actionResidual (act : Set Ω) (e y reg : Ω → ℝ) : Ω → ℝ :=
  fun x => (act.indicator (y - reg)) x / e x

/-- The residual itself is square integrable under the paper's weighted outcome
variance assumption. Conditional mean and second moment are supplied for
the action-indicator-weighted outcome residual before dividing by propensity. -/
theorem action_residual_moments (hm : m ≤ mΩ) {act : Set Ω}
    (hact : MeasurableSet act) {e y reg v : Ω → ℝ} (he : Measurable[m] e)
    (hepos : ∀ᵐ x ∂μ, 0 < e x) (hy : MemLp y 2 μ) (hreg : MemLp reg 2 μ)
    (hv : Integrable (fun x => v x / e x) μ)
    (hzero : μ[act.indicator (y - reg) | m] =ᵐ[μ] (0 : Ω → ℝ))
    (hsecond : μ[act.indicator (fun x => (y x - reg x)^2) | m] =ᵐ[μ] e * v) :
    MemLp (actionResidual act e y reg) 2 μ ∧
    μ[actionResidual act e y reg | m] =ᵐ[μ] (0 : Ω → ℝ) ∧
    (∫ x, (actionResidual act e y reg x)^2 ∂μ) = ∫ x, v x / e x ∂μ := by
  let n := act.indicator (y - reg)
  let z := act.indicator (fun x => (y x - reg x)^2)
  let w := fun x => ((e x)^2)⁻¹
  let r := actionResidual act e y reg
  have hn : Integrable n μ := ((hy.sub hreg).integrable (by norm_num)).indicator hact
  have hz : Integrable z μ := ((hy.sub hreg).integrable_sq).indicator hact
  have hzn : 0 ≤ᵐ[μ] z := by
    filter_upwards with x
    by_cases hmem : x ∈ act
    · simpa only [Pi.zero_apply, z, Set.indicator_of_mem hmem] using sq_nonneg (y x - reg x)
    · simp only [Pi.zero_apply, z, Set.indicator_of_notMem hmem, le_refl]
  have hzce : (fun x => μ[z | m] x * w x) =ᵐ[μ] (fun x => v x / e x) := by
    filter_upwards [hsecond, hepos] with x hx hp
    show μ[z | m] x * ((e x)^2)⁻¹ = v x / e x
    rw [hx]
    change (e x * v x) * ((e x)^2)⁻¹ = v x / e x
    field_simp [hp.ne']
  have hwm : Measurable[m] w := (he.pow_const 2).inv
  have hwn : 0 ≤ᵐ[μ] w :=
    Eventually.of_forall (fun x => inv_nonneg.mpr (sq_nonneg (e x)))
  obtain ⟨hzw, hzI⟩ := integrable_mul_and_integral_condExp hm hz hzn hwm hwn (hv.congr hzce.symm)
  have hsquare : ∀ x, z x * w x = (r x)^2 := by
    intro x
    by_cases hmem : x ∈ act
    · simp only [z, w, r, actionResidual, Set.indicator_of_mem hmem, Pi.sub_apply, div_pow]
      rw [div_eq_mul_inv]
    · simp [z, w, r, actionResidual, hmem]
  have hrI : (∫ x, (r x)^2 ∂μ) = ∫ x, v x / e x ∂μ := calc
    _ = ∫ x, z x * w x ∂μ := integral_congr_ae (Eventually.of_forall (fun x => (hsquare x).symm))
    _ = ∫ x, μ[z | m] x * w x ∂μ := hzI
    _ = _ := integral_congr_ae hzce
  have herm : Measurable e := he.mono hm le_rfl
  have hrm : AEStronglyMeasurable r μ := by
    change AEStronglyMeasurable (fun x => n x / e x) μ
    simp_rw [div_eq_mul_inv]
    exact hn.1.mul herm.inv.aestronglyMeasurable
  have hrlp : MemLp r 2 μ :=
    (memLp_two_iff_integrable_sq hrm).2 (hzw.congr (Eventually.of_forall hsquare))
  have hrMean : μ[r | m] =ᵐ[μ] (0 : Ω → ℝ) := by
    have hrEq : r = e⁻¹ * n := by
      funext x
      show n x / e x = (e x)⁻¹ * n x
      rw [div_eq_mul_inv, mul_comm]
    rw [hrEq]
    have hprod := condExp_mul_of_stronglyMeasurable_left he.inv.stronglyMeasurable
      (hrEq ▸ hrlp.integrable (by norm_num)) hn
    filter_upwards [hprod, hzero] with x h₁ h₀
    change μ[e⁻¹ * n | m] x = (e x)⁻¹ * μ[n | m] x at h₁
    change μ[n | m] x = 0 at h₀
    rw [h₁, h₀, mul_zero]
    rfl
  exact ⟨hrlp, hrMean, hrI⟩

end

section
variable {Ω A : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype A]
  [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Exact variance decomposition (app-contrast) on an arbitrary probability
space, with finite action alphabet and arbitrary outcome state space.
The first and second centered action moments express the definitions of
within-action outcome regression/variance under the given sigma algebra. -/
theorem influence_variance_general (hm : m ≤ mΩ) (coeff : A → ℝ)
    (treatment : Ω → A) (htreat : Measurable treatment)
    (e reg v : A → Ω → ℝ) (y : Ω → ℝ)
    (he : ∀ a, Measurable[m] (e a)) (hepos : ∀ a, ∀ᵐ x ∂μ, 0 < e a x)
    (hreg : ∀ a, MemLp (reg a) 2 μ) (hregm : ∀ a, Measurable[m] (reg a))
    (hy : MemLp y 2 μ) (hv : ∀ a, Integrable (fun x => v a x / e a x) μ)
    (hzero : ∀ a, μ[(treatment ⁻¹' {a}).indicator (y - reg a) | m] =ᵐ[μ] (0 : Ω → ℝ))
    (hsecond : ∀ a,
      μ[(treatment ⁻¹' {a}).indicator (fun x => (y x - reg a x)^2) | m] =ᵐ[μ] e a * v a) :
    let r := fun a => actionResidual (treatment ⁻¹' {a}) (e a) y (reg a)
    let g := contrastRegression coeff reg
    let influence := contrastRegression coeff r + (fun x => g x - ∫ x, g x ∂μ)
    variance influence μ = (∫ x, contrastResidual coeff e v x ∂μ) + variance g μ := by
  classical
  let r := fun a => actionResidual (treatment ⁻¹' {a}) (e a) y (reg a)
  let S := contrastRegression coeff r
  let G := contrastRegression coeff reg
  let f := S + G
  have har := fun a => action_residual_moments hm (htreat (measurableSet_singleton a))
    (he a) (hepos a) hy (hreg a) (hv a) (hzero a) (hsecond a)
  have hsL : MemLp S 2 μ := memLp_finsetSum Finset.univ
    (fun a _ => (har a).1.const_mul (coeff a))
  have hGL : MemLp G 2 μ := memLp_finsetSum Finset.univ
    (fun a _ => (hreg a).const_mul (coeff a))
  have hfL : MemLp f 2 μ := hsL.add hGL
  have hGm : Measurable[m] G := by
    change Measurable[m] (fun x => ∑ a, coeff a * reg a x)
    exact Finset.measurable_sum _ (fun a _ => measurable_const.mul (hregm a))
  have hSzero : μ[S | m] =ᵐ[μ] (0 : Ω → ℝ) := by
    let term := fun a x => coeff a * r a x
    have hSsum : (∑ a, term a) = S := by
      funext x
      simp only [Finset.sum_apply, S, contrastRegression, term]
    have hsum := condExp_finsetSum (s := Finset.univ) (f := term)
      (fun a _ => ((har a).1.const_mul (coeff a)).integrable (by norm_num)) m
    rw [hSsum] at hsum
    have hEach : ∀ a, μ[term a | m] =ᵐ[μ] (0 : Ω → ℝ) := by
      intro a
      have hscale := condExp_smul (coeff a) (r a) m (μ := μ)
      filter_upwards [hscale, (har a).2.1] with x hx hz
      change μ[term a | m] x = coeff a * μ[r a | m] x at hx
      change μ[r a | m] x = 0 at hz
      rw [hx, hz, mul_zero]
      rfl
    refine hsum.trans ?_
    filter_upwards [ae_all_iff.2 hEach] with x hx
    simp only [Finset.sum_apply, Pi.zero_apply] at hx ⊢
    simp only [hx, Finset.sum_const_zero]
  have hce : μ[f | m] =ᵐ[μ] G := by
    have hgf : μ[G | m] = G :=
      condExp_of_stronglyMeasurable hm hGm.stronglyMeasurable (hGL.integrable (by norm_num))
    have hadd := condExp_add (hsL.integrable (by norm_num)) (hGL.integrable (by norm_num)) m
    filter_upwards [hadd, hSzero] with x ha hs
    simpa only [f, Pi.add_apply, Pi.zero_apply, hs, hgf, zero_add] using ha
  have hSsq : (∫ x, (S x)^2 ∂μ) = ∫ x, contrastResidual coeff e v x ∂μ := by
    have hpoint : ∀ x, (S x)^2 = ∑ a, coeff a ^ 2 * (r a x)^2 := by
      intro x
      have hvanish : ∀ a, a ≠ treatment x → r a x = 0 := by
        intro a ha
        change (treatment ⁻¹' {a}).indicator (y - reg a) x / e a x = 0
        have hx : x ∉ treatment ⁻¹' {a} := fun h => ha (Set.mem_singleton_iff.mp h).symm
        simp only [Set.indicator_of_notMem hx, zero_div]
      have hSone : S x = coeff (treatment x) * r (treatment x) x := by
        change (∑ a, coeff a * r a x) = _
        refine Finset.sum_eq_single (treatment x) (fun a _ ha => ?_)
          (fun hfalse => (hfalse (Finset.mem_univ _)).elim)
        simp only [hvanish a ha, mul_zero]
      rw [hSone, mul_pow]
      symm
      refine Finset.sum_eq_single (treatment x) (fun a _ ha => ?_)
        (fun hfalse => (hfalse (Finset.mem_univ _)).elim)
      simp [hvanish a ha]
    calc
      _ = ∫ x, ∑ a, coeff a ^ 2 * (r a x)^2 ∂μ := integral_congr_ae (Eventually.of_forall hpoint)
      _ = ∑ a, ∫ x, coeff a ^ 2 * (r a x)^2 ∂μ :=
        integral_finsetSum _ (fun a _ => (har a).1.integrable_sq.const_mul _)
      _ = ∑ a, ∫ x, coeff a ^ 2 * (v a x / e a x) ∂μ := by
        apply Finset.sum_congr rfl
        intro a _
        rw [integral_const_mul, integral_const_mul, (har a).2.2]
      _ = _ := (integral_finsetSum _ (fun a _ => (hv a).const_mul _)).symm
  change variance (S + (fun x => G x - (∫ u, G u ∂μ))) μ = _
  have hcenter : S + (fun x => G x - (∫ u, G u ∂μ)) =
      (fun x => f x - (∫ u, G u ∂μ)) := by
    funext x
    change S x + (G x - (∫ u, G u ∂μ)) = (S x + G x) - (∫ u, G u ∂μ)
    ring
  have hfVar : variance f μ = variance G μ + ∫ x, (S x)^2 ∂μ := by
    rw [variance_condExp_split hm hfL, variance_congr hce]
    congr 1
    apply integral_congr_ae
    filter_upwards [hce] with x hx
    change (S x + G x - μ[f | m] x)^2 = (S x)^2
    rw [hx, add_sub_cancel_right]
  rw [hcenter, variance_sub_const hfL.aestronglyMeasurable, hfVar, hSsq, add_comm]

end

#print axioms action_residual_moments
#print axioms influence_variance_general

end NPAdjustment
