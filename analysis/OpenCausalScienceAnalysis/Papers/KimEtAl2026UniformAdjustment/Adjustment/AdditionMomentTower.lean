import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.GeneralAddition

namespace NPAdjustment

open MeasureTheory Filter
open scoped ENNReal

section
variable {Ω : Type*} {coarse fine : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Common positive propensity cancels in the tower of a first or second raw
moment supported on a given action. The fine weighted field is integrable by
the conditional-expectation representation, without a uniform e lower bound. -/
theorem condExp_tower_cancel_propensity (hcf : coarse ≤ fine) (hfm : fine ≤ mΩ)
    {e raw rf rc : Ω → ℝ}
    (he : Measurable[coarse] e) (hepos : ∀ᵐ x ∂μ, 0 < e x)
    (hrf : Integrable rf μ)
    (hf : μ[raw | fine] =ᵐ[μ] e * rf) (hc : μ[raw | coarse] =ᵐ[μ] e * rc) :
    μ[rf | coarse] =ᵐ[μ] rc := by
  have herf : Integrable (e * rf) μ := integrable_condExp.congr hf
  have hpull : μ[e * rf | coarse] =ᵐ[μ] e * μ[rf | coarse] :=
    condExp_mul_of_stronglyMeasurable_left he.stronglyMeasurable herf hrf
  have hprod : e * μ[rf | coarse] =ᵐ[μ] e * rc :=
    hpull.symm.trans
      ((condExp_congr_ae (m := coarse) hf.symm).trans
        ((condExp_condExp_of_le hcf hfm).trans hc))
  filter_upwards [hprod, hepos] with x hx hpx
  exact mul_left_cancel₀ hpx.ne' hx

/-- Expand the within-action square around the coarse regression; cross terms
have conditional mean determined by the coarse regression. -/
theorem condExp_variance_mixture (hcm : coarse ≤ mΩ) {mf mc vf vc : Ω → ℝ}
    (hmf : MemLp mf 2 μ) (hmc : MemLp mc 2 μ)
    (hmcMeas : Measurable[coarse] mc) (hvf : Integrable vf μ)
    (hmean : μ[mf | coarse] =ᵐ[μ] mc)
    (hsecond : μ[vf + mf ^ 2 | coarse] =ᵐ[μ] vc + mc ^ 2) :
    μ[fun x => vf x + (mf x - mc x) ^ 2 | coarse] =ᵐ[μ] vc := by
  let v₂ := vf + mf^2
  let cross := (2 : ℝ) • (mc * mf)
  have h₁ : Integrable v₂ μ := hvf.add hmf.integrable_sq
  have hcross : Integrable (mc * mf) μ := hmc.integrable_mul hmf
  have h₂ : Integrable cross μ := hcross.const_mul 2
  have h₃ : Integrable (mc ^ 2) μ := hmc.integrable_sq
  have hEq : (fun x => vf x + (mf x - mc x)^2) = v₂ - cross + mc^2 := by
    funext x
    change vf x + (mf x - mc x)^2 =
      vf x + mf x^2 - 2 * (mc x * mf x) + mc x^2
    ring
  have hcrossExp : μ[mc * mf | coarse] =ᵐ[μ] mc * μ[mf | coarse] :=
    condExp_mul_of_stronglyMeasurable_left hmcMeas.stronglyMeasurable
      hcross (hmf.integrable (by norm_num))
  have hcross2 : μ[cross | coarse] =ᵐ[μ] (2 : ℝ) • (mc ^ 2) := by
    have hscale := condExp_smul (2 : ℝ) (mc * mf) coarse (μ := μ)
    filter_upwards [hscale, hcrossExp, hmean] with x hs hx hm
    change μ[cross | coarse] x = 2 * mc x^2
    change μ[cross | coarse] x = 2 * μ[mc * mf | coarse] x at hs
    change μ[mc * mf | coarse] x = mc x * μ[mf | coarse] x at hx
    rw [hs, hx, hm, pow_two]
  have hmc2Meas : StronglyMeasurable[coarse] (mc ^ 2) := by
    change StronglyMeasurable[coarse] (fun x => mc x ^ 2)
    exact (hmcMeas.pow_const 2).stronglyMeasurable
  have hmc2 : μ[mc ^ 2 | coarse] = mc ^ 2 :=
    condExp_of_stronglyMeasurable hcm hmc2Meas h₃
  rw [hEq]
  have hsub := condExp_sub h₁ h₂ coarse
  have hadd := condExp_add (h₁.sub h₂) h₃ coarse
  filter_upwards [hsub, hadd, hsecond, hcross2] with x hs ha hsec hx
  change μ[v₂ - cross + mc ^ 2 | coarse] x =
    μ[v₂ - cross | coarse] x + μ[mc ^ 2 | coarse] x at ha
  change μ[v₂ - cross | coarse] x =
    μ[v₂ | coarse] x - μ[cross | coarse] x at hs
  change μ[v₂ | coarse] x = vc x + mc x ^ 2 at hsec
  change μ[cross | coarse] x = (2 : ℝ) * mc x ^ 2 at hx
  rw [ha, hs, hsec, hx, hmc2]
  change vc x + mc x ^ 2 - 2 * mc x ^ 2 + mc x ^ 2 = vc x
  ring

/-- Recover the conditional moments needed by the addition comparison from
the raw first and second moments weighted by the observed action indicator.
One instantiates raw1 and raw2 with 1{A=a}*Y and 1{A=a}*Y^2, respectively;
the hypotheses use their coarse and fine conditional moment representations. -/
theorem addition_moments_from_raw_moments (hcf : coarse ≤ fine) (hfm : fine ≤ mΩ)
    {raw1 raw2 e mf mc vf vc : Ω → ℝ}
    (he : Measurable[coarse] e) (hepos : ∀ᵐ x ∂μ, 0 < e x)
    (hmf : MemLp mf 2 μ) (hmc : MemLp mc 2 μ)
    (hmcMeas : Measurable[coarse] mc) (hvf : Integrable vf μ)
    (hf₁ : μ[raw1 | fine] =ᵐ[μ] e * mf)
    (hc₁ : μ[raw1 | coarse] =ᵐ[μ] e * mc)
    (hf₂ : μ[raw2 | fine] =ᵐ[μ] e * (vf + mf ^ 2))
    (hc₂ : μ[raw2 | coarse] =ᵐ[μ] e * (vc + mc ^ 2)) :
    (mc =ᵐ[μ] μ[mf | coarse]) ∧
    vc =ᵐ[μ] μ[fun x => vf x + (mf x - mc x)^2 | coarse] := by
  have hmean := condExp_tower_cancel_propensity hcf hfm he hepos
    (hmf.integrable (by norm_num)) hf₁ hc₁
  have hsecond := condExp_tower_cancel_propensity hcf hfm he hepos
    (hvf.add hmf.integrable_sq) hf₂ hc₂
  exact ⟨hmean.symm,
    (condExp_variance_mixture (hcf.trans hfm) hmf hmc hmcMeas hvf hmean hsecond).symm⟩

end

#print axioms condExp_tower_cancel_propensity
#print axioms condExp_variance_mixture
#print axioms addition_moments_from_raw_moments

end NPAdjustment
