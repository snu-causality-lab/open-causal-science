import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.ActionWeightedRawMoments
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.OutcomeCondDistrib

namespace NPAdjustment

open MeasureTheory Filter ProbabilityTheory

section
variable {Ω A C D : Type*} [mΩ : MeasurableSpace Ω]
  [mA : MeasurableSpace A] [mC : MeasurableSpace C] [mD : MeasurableSpace D]
  [MeasurableSingletonClass A] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Deletion's common raw outcome moment in propensity-weighted form. Set
moment to the identity for the first moment and to the square for the second. -/
theorem deletion_raw_moments_of_same_condDistrib
    (treatment : Ω → A) (c : Ω → C) (d : Ω → D) (y : Ω → ℝ)
    (ht : Measurable treatment) (hc : Measurable c) (hd : Measurable d)
    (hy : AEMeasurable y μ) (moment : ℝ → ℝ) (hm : StronglyMeasurable moment)
    (hi : Integrable (fun x => moment (y x)) μ) (field : A → Ω → ℝ)
    (hFieldM : ∀ a, Measurable[mC.comap c] (field a))
    (hFieldI : ∀ a, Integrable (field a) μ)
    (hLow : μ[fun x => moment (y x) | (mA.prod mC).comap (fun x => (treatment x, c x))]
      =ᵐ[μ] fun x => field (treatment x) x)
    (hLaw : condDistrib y (fun x => ((treatment x, c x), d x)) μ
      =ᵐ[μ.map (fun x => ((treatment x, c x), d x))]
      (condDistrib y (fun x => (treatment x, c x)) μ).prodMkRight D)
    (a : A) :
    let cf := (mC.prod mD).comap (fun x => (c x, d x))
    let cc := mC.comap c
    let act := treatment ⁻¹' {a}
    let obs := fun x => moment (y x)
    (μ[act.indicator obs | cf] =ᵐ[μ] μ[eventOne act | cf] * field a) ∧
    (μ[act.indicator obs | cc] =ᵐ[μ] μ[eventOne act | cc] * field a) := by
  intro cf cc act obs
  let jointC := fun x => (treatment x, c x)
  let jointF := fun x => (jointC x, d x)
  let jf := ((mA.prod mC).prod mD).comap jointF
  let jc := (mA.prod mC).comap jointC
  let _ambient : MeasurableSpace Ω := mΩ
  have hCf : cc ≤ cf :=
    MeasurableSpace.comap_le_comap_of_eq_comp Prod.fst measurable_fst rfl
  have hCJ : cc ≤ jc :=
    MeasurableSpace.comap_le_comap_of_eq_comp Prod.snd measurable_snd rfl
  have hFJ : cf ≤ jf :=
    MeasurableSpace.comap_le_comap_of_eq_comp
      (fun z : (A × C) × D => (z.1.2, z.2))
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd) rfl
  have hTC : Measurable[jc] treatment :=
    measurable_fst.comp (comap_measurable jointC)
  have hTF : Measurable[jf] treatment :=
    (measurable_fst.comp measurable_fst).comp (comap_measurable jointF)
  have hjc : Measurable[mΩ] jointC := ht.prodMk hc
  have hjf : Measurable[mΩ] jointF := hjc.prodMk hd
  have hHigh : μ[obs | jf] =ᵐ[μ] fun x => field (treatment x) x :=
    (outcome_moment_same_of_condDistrib (μ := μ) hy hjc hd hLaw hm hi).trans hLow
  exact ⟨action_weighted_raw_moment hFJ hjf.comap_le hTF hi hHigh a
      ((hFieldM a).mono hCf le_rfl) (hFieldI a),
    action_weighted_raw_moment hCJ hjc.comap_le hTC hi hLow a (hFieldM a) (hFieldI a)⟩

end

#print axioms deletion_raw_moments_of_same_condDistrib

end NPAdjustment
