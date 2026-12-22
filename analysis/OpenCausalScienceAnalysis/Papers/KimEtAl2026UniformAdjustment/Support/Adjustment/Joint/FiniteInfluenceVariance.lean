import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.VarianceComparisons

namespace NPAdjustment

open scoped BigOperators

/-- Contrast influence function in one stratum: only the observed action
contributes a residual; all action regressions contribute the center term. -/
noncomputable def influenceAt {α β : Type*} [Fintype α]
    (coeff e m : α → ℝ) (y : α → β → ℝ) (center : ℝ) (a : α) (b : β) : ℝ :=
  (coeff a / e a) * (y a b - m a) + (contrast coeff m - center)

private theorem weighted_scaled_residual_mean {β : Type*} [Fintype β]
    (w f : β → ℝ) (m k : ℝ) (hw : ∑ b, w b = 1)
    (hm : average w f = m) :
    average w (fun b => k * (f b - m)) = 0 := by
  rw [average_scale, average_sub, average_const, hw, hm]
  ring

/-- Conditional influence mean. Across strata this integrates to zero when
center is the average contrast regression. -/
theorem influence_stratum_mean {α β : Type*} [Fintype α] [Fintype β]
    (coeff e m : α → ℝ) (w y : α → β → ℝ) (center : ℝ)
    (he_sum : ∑ a, e a = 1) (hw : ∀ a, ∑ b, w a b = 1)
    (hm : ∀ a, average (w a) (y a) = m a) :
    average e (fun a => average (w a) (influenceAt coeff e m y center a)) =
      contrast coeff m - center := by
  have hcond : ∀ a, average (w a) (influenceAt coeff e m y center a) =
      contrast coeff m - center := by
    intro a
    change average (w a) (fun b => (coeff a / e a) * (y a b - m a) +
      (contrast coeff m - center)) = _
    rw [average_add,
      weighted_scaled_residual_mean (w a) (y a) (m a) (coeff a / e a) (hw a) (hm a),
      average_const, hw a, one_mul, zero_add]
  rw [show (fun a => average (w a) (influenceAt coeff e m y center a)) =
      (fun _ => contrast coeff m - center) from funext hcond,
    average_const, he_sum, one_mul]

/-- Conditional second moment of the actual finite contrast influence function,
whose overall mean zero turns this decomposition into (app-contrast). -/
theorem influence_stratum_square {α β : Type*} [Fintype α] [Fintype β]
    (coeff e m v : α → ℝ) (w y : α → β → ℝ) (center : ℝ)
    (he : ∀ a, 0 < e a) (he_sum : ∑ a, e a = 1) (hw : ∀ a, ∑ b, w a b = 1)
    (hm : ∀ a, average (w a) (y a) = m a)
    (hv : ∀ a, average (w a) (fun b => (y a b - m a) ^ 2) = v a) :
    average e (fun a => average (w a) (fun b => (influenceAt coeff e m y center a b) ^ 2)) =
      varianceStratum coeff e m v center := by
  let c := contrast coeff m - center
  have hcond : ∀ a, average (w a) (fun b => (influenceAt coeff e m y center a b) ^ 2) =
      (coeff a / e a) ^ 2 * v a + c ^ 2 := by
    intro a
    let k := coeff a / e a
    let r := fun b => k * (y a b - m a)
    have hzero : average (w a) r = 0 :=
      weighted_scaled_residual_mean (w a) (y a) (m a) k (hw a) (hm a)
    calc
      _ = average (w a) (fun b => (r b - (-c)) ^ 2) := by
        simp only [influenceAt, r, k, c, sub_neg_eq_add]
      _ = average (w a) (fun b => r b ^ 2) + c ^ 2 := by
        rw [average_square_shift (w a) r 0 (-c) (hw a) hzero]
        simp only [sub_zero, zero_sub, neg_sq]
      _ = _ := by
        simp only [r, mul_pow, average_scale, hv, k]
  have hres : average e (fun a => (coeff a / e a) ^ 2 * v a) = residual coeff e v := by
    unfold average residual
    exact Finset.sum_congr rfl (fun a _ => by
      change e a * ((coeff a / e a) ^ 2 * v a) = coeff a ^ 2 * v a / e a
      field_simp [(he a).ne'])
  rw [show (fun a => average (w a) (fun b => (influenceAt coeff e m y center a b) ^ 2)) =
      (fun a => (coeff a / e a) ^ 2 * v a + c ^ 2) from funext hcond,
    average_add, average_const, he_sum, one_mul, hres, varianceStratum]

/-- Mean zero of the finite contrast influence function under the correct
centering, with outcome weights conditional on stratum and actual action. -/
theorem finite_influence_mean_zero {α β ζ : Type*}
    [Fintype α] [Fintype β] [Fintype ζ] (coeff : α → ℝ) (p : ζ → ℝ)
    (e m : ζ → α → ℝ) (w y : ζ → α → β → ℝ)
    (hp : ∑ z, p z = 1) (he_sum : ∀ z, ∑ a, e z a = 1)
    (hw : ∀ z a, ∑ b, w z a b = 1)
    (hm : ∀ z a, average (w z a) (y z a) = m z a) :
    let center := average p (fun z => contrast coeff (m z))
    average p (fun z => average (e z) (fun a => average (w z a)
      (influenceAt coeff (e z) (m z) (y z) center a))) = 0 := by
  dsimp only
  let center := average p (fun z => contrast coeff (m z))
  have hcond : ∀ z, average (e z) (fun a => average (w z a)
      (influenceAt coeff (e z) (m z) (y z) center a)) =
      contrast coeff (m z) - center := fun z =>
    influence_stratum_mean coeff (e z) (m z) (w z) (y z) center (he_sum z) (hw z) (hm z)
  change average p (fun z => average (e z) (fun a => average (w z a)
    (influenceAt coeff (e z) (m z) (y z) center a))) = 0
  rw [show (fun z => average (e z) (fun a => average (w z a)
      (influenceAt coeff (e z) (m z) (y z) center a))) =
      (fun z => contrast coeff (m z) - center) from funext hcond,
    average_sub, average_const, hp, one_mul]
  exact sub_self center


/-- Exact finite (app-contrast), including the entire variance of the
contrast regression. The left side is the variance by its second-moment formula. -/
theorem finite_influence_variance {α β ζ : Type*}
    [Fintype α] [Fintype β] [Fintype ζ] (coeff : α → ℝ) (p : ζ → ℝ)
    (e m v : ζ → α → ℝ) (w y : ζ → α → β → ℝ)
    (hp : ∑ z, p z = 1) (he : ∀ z a, 0 < e z a)
    (he_sum : ∀ z, ∑ a, e z a = 1) (hw : ∀ z a, ∑ b, w z a b = 1)
    (hm : ∀ z a, average (w z a) (y z a) = m z a)
    (hv : ∀ z a, average (w z a) (fun b => (y z a b - m z a) ^ 2) = v z a) :
    let center := average p (fun z => contrast coeff (m z))
    let avgInfluenceFn := fun g : ℝ → ℝ => average p (fun z =>
      average (e z) (fun a => average (w z a) (fun b =>
        g (influenceAt coeff (e z) (m z) (y z) center a b))))
    avgInfluenceFn (fun x => x ^ 2) - (avgInfluenceFn id) ^ 2 =
      average p (fun z => residual coeff (e z) (v z)) +
      average p (fun z => (contrast coeff (m z) - center) ^ 2) := by
  dsimp only [id]
  let center := average p (fun z => contrast coeff (m z))
  have hmean : average p (fun z => average (e z) (fun a =>
      average (w z a) (fun b => influenceAt coeff (e z) (m z) (y z) center a b))) = 0 :=
    finite_influence_mean_zero coeff p e m w y hp he_sum hw hm
  have hsq : ∀ z, average (e z) (fun a =>
      average (w z a) (fun b => (influenceAt coeff (e z) (m z) (y z) center a b) ^ 2)) =
      varianceStratum coeff (e z) (m z) (v z) center := fun z =>
    influence_stratum_square coeff (e z) (m z) (v z) (w z) (y z) center
      (he z) (he_sum z) (hw z) (hm z) (hv z)
  change (average p (fun z => average (e z) (fun a =>
      average (w z a) (fun b => (influenceAt coeff (e z) (m z) (y z) center a b) ^ 2)))) -
      (average p (fun z => average (e z) (fun a =>
      average (w z a) (fun b => influenceAt coeff (e z) (m z) (y z) center a b)))) ^ 2 = _
  rw [hmean, show (0 : ℝ) ^ 2 = 0 by ring, sub_zero]
  rw [show (fun z => average (e z) (fun a =>
      average (w z a) (fun b => (influenceAt coeff (e z) (m z) (y z) center a b) ^ 2))) =
      (fun z => varianceStratum coeff (e z) (m z) (v z) center) from funext hsq]
  exact average_add p (fun z => residual coeff (e z) (v z))
    (fun z => (contrast coeff (m z) - center) ^ 2)

#print axioms influence_stratum_mean
#print axioms influence_stratum_square
#print axioms finite_influence_mean_zero
#print axioms finite_influence_variance

end NPAdjustment
