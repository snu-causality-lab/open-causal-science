import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.ActionWeightedRawMoments

/-! Reconstruct conditioning on the observed action and covariates from
all finite action-weighted conditional moments. -/

namespace NPAdjustment

open MeasureTheory Filter

variable {Ω A C : Type*} [mΩ : MeasurableSpace Ω] [mA : MeasurableSpace A]
  [mC : MeasurableSpace C] [Fintype A] [MeasurableSingletonClass A]
  {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The converse of `action_weighted_raw_moment` on the sigma algebra
of the actual action and covariate pair. -/
theorem joint_raw_moment_of_action_rows {t : Ω → A} {c : Ω → C}
    (ht : Measurable t) (hc : Measurable c) {raw : Ω → ℝ} (hraw : Integrable raw μ)
    {field : A → Ω → ℝ} (hf : ∀ a, Measurable[mC.comap c] (field a))
    (hfi : ∀ a, Integrable (field a) μ)
    (rows : ∀ a, μ[(t ⁻¹' {a}).indicator raw | mC.comap c] =ᵐ[μ]
      μ[eventOne (t ⁻¹' {a}) | mC.comap c] * field a) :
    μ[raw | (mA.prod mC).comap (fun x => (t x, c x))] =ᵐ[μ]
      fun x => field (t x) x := by
  classical
  let pair := fun x => (t x, c x)
  let lo : Unit → MeasurableSpace Ω := fun _ => mC.comap c
  let hi : Unit → MeasurableSpace Ω := fun _ => (mA.prod mC).comap pair
  let act := fun a : A => t ⁻¹' {a}
  let iw := fun (f : A → Ω → ℝ) a => (act a).indicator (f a)
  have hhi : hi () ≤ mΩ := (ht.prodMk hc).comap_le
  have hlo : lo () ≤ mΩ := hc.comap_le
  have pairJ : Measurable[hi ()] pair := fun s hs => ⟨s, hs, rfl⟩
  have tJ : Measurable[hi ()] t := measurable_fst.comp pairJ
  have cJ : Measurable[hi ()] c := measurable_snd.comp pairJ
  have loHi : lo () ≤ hi () := cJ.comap_le
  have aJ (a : A) : MeasurableSet[hi ()] (act a) := tJ (measurableSet_singleton a)
  have aM (a : A) : MeasurableSet (act a) := hhi _ (aJ a)
  have iwI (f : A → Ω → ℝ) (h : ∀ a, Integrable (f a) μ) (a : A) :
      Integrable (iw f a) μ := (h a).indicator (aM a)
  have pointSum (f : A → Ω → ℝ) : (∑ a, iw f a) = fun x => ∑ a, iw f a x := by
    funext x
    simp only [Finset.sum_apply]
  have combine (f : A → Ω → ℝ) : (∑ a, iw f a) = fun x => f (t x) x := by
    funext x
    simp [iw, act, Finset.sum_apply, Set.indicator_apply]
  have readI : Integrable (fun x => field (t x) x) μ := by
    rw [← combine, pointSum]
    exact integrable_finsetSum Finset.univ (fun a _ => iwI _ hfi a)
  have readM : StronglyMeasurable[hi ()] (fun x => field (t x) x) := by
    rw [← combine]
    apply Finset.stronglyMeasurable_sum
    intro a _
    exact ((hf a).mono loHi le_rfl).stronglyMeasurable.indicator (aJ a)
  have sameLow (a : A) : μ[iw (fun _ => raw) a | lo ()] =ᵐ[μ] μ[iw field a | lo ()] := by
    have eq := indicator_eq_mul_eventOne (act a) (field a)
    have iint := eventOne_integrable (μ := μ) (aM a)
    have pull := condExp_mul_of_stronglyMeasurable_left (hf a).stronglyMeasurable
      (by rw [← eq]; exact iwI _ hfi a) iint
    change μ[iw (fun _ => raw) a | lo ()] =ᵐ[μ] μ[(act a).indicator (field a) | lo ()]
    rw [eq]
    exact (rows a).trans ((EventuallyEq.of_eq (mul_comm _ _)).trans pull.symm)
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hhi hraw
    (fun _ _ _ => readI.integrableOn) ?_ readM.aestronglyMeasurable
  rintro s ⟨B, hB, rfl⟩ _
  let pull := fun a : A => (fun p : C => (a, p)) ⁻¹' B
  let cut := fun a : A => c ⁻¹' pull a
  have cutMeas (a : A) : MeasurableSet[lo ()] (cut a) :=
    ⟨pull a, (measurable_const.prodMk measurable_id) hB, rfl⟩
  have cutM (a : A) : MeasurableSet (cut a) := hlo _ (cutMeas a)
  have sM : MeasurableSet (pair ⁻¹' B) := (ht.prodMk hc) hB
  have agree (f : A → Ω → ℝ) (a : A) :
      (∫ x in pair ⁻¹' B, iw f a x ∂μ) = ∫ x in cut a, iw f a x ∂μ := by
    rw [← integral_indicator sM, ← integral_indicator (cutM a)]
    apply integral_congr_ae
    refine Eventually.of_forall (fun x => ?_)
    by_cases h : t x = a
    · simp [iw, act, cut, pull, pair, h, Set.indicator_apply]
    · simp [iw, act, h, Set.indicator_apply]
  have term (a : A) : (∫ x in pair ⁻¹' B, iw field a x ∂μ) =
      ∫ x in pair ⁻¹' B, iw (fun _ => raw) a x ∂μ := by
    rw [agree field, agree (fun _ => raw)]
    rw [← setIntegral_condExp hlo (iwI _ hfi a) (cutMeas a),
      ← setIntegral_condExp hlo (iwI _ (fun _ => hraw) a) (cutMeas a)]
    exact integral_congr_ae (ae_restrict_of_ae (sameLow a).symm)
  change (∫ x in pair ⁻¹' B, field (t x) x ∂μ) = ∫ x in pair ⁻¹' B, raw x ∂μ
  have const : (∑ a, iw (fun _ => raw) a) = raw := combine (fun _ => raw)
  rw [← combine field, ← const, pointSum field, pointSum (fun _ => raw)]
  rw [integral_finsetSum _ (fun a _ => (iwI _ hfi a).integrableOn),
    integral_finsetSum _ (fun a _ => (iwI _ (fun _ => hraw) a).integrableOn)]
  exact Finset.sum_congr rfl (fun a _ => term a)

end NPAdjustment

#print axioms NPAdjustment.joint_raw_moment_of_action_rows
