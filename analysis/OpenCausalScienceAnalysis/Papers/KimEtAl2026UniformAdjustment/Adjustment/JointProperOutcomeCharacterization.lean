import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointCommonPropensity
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointCommonParity
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointUniformCharacterization

namespace NPAdjustment.JointCommonModel

open CtfLean.BowDownward
open NPAdjustment.JointFullGraphCharacterization

variable {n : ℕ} {edge : Rel (Fin n)} {seen A : Fin n → Prop} {y : Fin n}
  {label : Fin n → Type} [∀ v, Fintype (label v)]

omit [∀ v, Fintype (label v)] in
private theorem treatment_nonempty (setup : Setup edge seen A y) : ∃ v, A v := by
  obtain ⟨_, a, _, belongs, _⟩ := setup.targetRoot
  exact ⟨a, belongs⟩

/-- All strict comparisons have witnesses in the model for sufficiency. -/
theorem strict_comparisons (setup : Setup edge seen A y) (two : ∀ v, A v → Bool ↪ label v)
    (coeff : JointAction A label → ℝ) (nonzero : ∃ a, coeff a ≠ 0) : StrictComparisons setup coeff where
  omitted := fun z missing => JointParity.common_omitted_strict setup z missing two
    (treatment_nonempty setup) coeff nonzero
  extra := strict_extra_witness (setup := setup) two coeff nonzero
  conditionI := fun failed => JointParity.common_conditionI_strict setup failed two
    (treatment_nonempty setup) coeff nonzero
  conditionII := strict_conditionII_witness (setup := setup) two coeff nonzero

/-- The optimizer collection for a fixed nonzero joint contrast. -/
theorem uniformly_optimal_contrast_iff (setup : Setup edge seen A y) (two : ∀ v, A v → Bool ↪ label v)
    (coeff : JointAction A label → ℝ) (nonzero : ∃ a, coeff a ≠ 0) (z : ValidDesign edge seen A y) :
    UniformContrast setup coeff z ↔ candidateSuperset z ∧
      JointConditionI.passes (Setup.projected edge seen) A y ∧
      JointConditionI.passesII (Setup.projected edge seen) A y :=
  uniform_contrast_iff_of_strict_comparisons coeff (strict_comparisons setup two coeff nonzero) z

/-- A single design is chosen for all distributions and joint actions. -/
theorem uniformly_optimal_means_iff (setup : Setup edge seen A y) (two : ∀ v, A v → Bool ↪ label v)
    (z : ValidDesign edge seen A y) :
    UniformMeans (label := label) setup z ↔ candidateSuperset z ∧
      JointConditionI.passes (Setup.projected edge seen) A y ∧
      JointConditionI.passesII (Setup.projected edge seen) A y := by
  let : Nonempty (JointAction A label) := ⟨fun v => two v.val v.property false⟩
  exact uniform_means_iff_of_strict_comparisons (strict_comparisons setup two) z

/-- Both existence criteria are decided by Conditions I and II. -/
theorem existence_iff (setup : Setup edge seen A y) (two : ∀ v, A v → Bool ↪ label v)
    (coeff : JointAction A label → ℝ) (nonzero : ∃ a, coeff a ≠ 0) :
    ((∃ z, UniformMeans (label := label) setup z) ↔
      JointConditionI.passes (Setup.projected edge seen) A y ∧
      JointConditionI.passesII (Setup.projected edge seen) A y) ∧
    ((∃ z, UniformContrast setup coeff z) ↔
      JointConditionI.passes (Setup.projected edge seen) A y ∧
      JointConditionI.passesII (Setup.projected edge seen) A y) := by
  constructor
  · constructor
    · rintro ⟨z, best⟩
      exact ((uniformly_optimal_means_iff setup two z).mp best).2
    · rintro ⟨first, second⟩
      exact ⟨candidate setup, candidate_uniform_means setup first second⟩
  · constructor
    · rintro ⟨z, best⟩
      exact ((uniformly_optimal_contrast_iff setup two coeff nonzero z).mp best).2
    · rintro ⟨first, second⟩
      exact ⟨candidate setup, candidate_uniform_contrast setup first second coeff⟩

end NPAdjustment.JointCommonModel

#print axioms NPAdjustment.JointCommonModel.strict_comparisons
#print axioms NPAdjustment.JointCommonModel.uniformly_optimal_contrast_iff
#print axioms NPAdjustment.JointCommonModel.uniformly_optimal_means_iff
#print axioms NPAdjustment.JointCommonModel.existence_iff
