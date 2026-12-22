import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointCommonModel
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointFiniteInfluence

namespace NPAdjustment.JointCommonModel

open MeasureTheory ProbabilityTheory
open CtfLean.BowDownward
open OpenCausalScience.Probability Adjustment.GlobalMarkov
open NPAdjustment.DagAdjustmentCompletion NPAdjustment.GlobalMarkovLink
open NPAdjustment.JointFullGraphCharacterization NPAdjustment.JointKernelMarkov
open NPAdjustment.JointObservedVariance NPAdjustment.JointFiniteMeasure
open scoped Classical

variable {n : ℕ} {edge : Rel (Fin n)} {seen A : Fin n → Prop} {y : Fin n}
  {setup : Setup edge seen A y} {label : Fin n → Type}
  {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [StandardBorelSpace Ω] [singleΩ : MeasurableSingletonClass Ω]
  {E : Fin n → Type} [∀ i, Fintype (E i)] [∀ i, MeasurableSpace (E i)]
  [∀ i, StandardBorelSpace (E i)] [∀ i, Nonempty (E i)]
  {X : ∀ i, Ω → E i} {read : E y → ℝ}

/-- Only realized covariate profiles matter for common-model positivity.
The joint action and every valid covariate design are quantified together. -/
def PositiveCells (_setup : Setup edge seen A y) (mass : Mass Ω) (X : ∀ i, Ω → E i) : Prop :=
  ∀ (z : ValidDesign edge seen A y) a u,
    0 < JointFiniteProxy.cellMass mass.prob (obs X A) (obs X z.val) a (obs X z.val u)

/-- A discrete full-DAG Markov law with positive joint action cells belongs
to the same common model as the arbitrary Borel laws. -/
noncomputable def Law.ofPositiveFinite (mass : Mass Ω)
    (factorizes : ParentKernelLaw mass.measure (toDAG edge setup.rank setup.ranked) X)
    (hread : Measurable read) (inj : Function.Injective read)
    (names : ∀ (v : Subtype A), E v.val ≃ label v.val) (positive : PositiveCells setup mass X) :
    Law setup label where
  Sample := Ω
  State := E
  μ := mass.measure
  X := X
  factorizes := factorizes
  outcome := read
  outcomeMeasurable := hread
  outcomeInjective := inj
  treatmentNames := names
  moments :=
    ⟨hread.comp (factorizes.measurable y), finite_square mass _, fun z hz =>
      momentsOfPositiveCells mass (obs X A) (obs X z) (read ∘ X y) (positive ⟨z, hz⟩)⟩

include singleΩ in
/-- The comparison of an admitted finite law uses its exact finite variance
with the treatment labels fixed in the ambient model. -/
theorem finite_loss_eq (mass : Mass Ω)
    (factorizes : ParentKernelLaw mass.measure (toDAG edge setup.rank setup.ranked) X)
    (hread : Measurable read) (inj : Function.Injective read)
    (names : ∀ (v : Subtype A), E v.val ≃ label v.val) (positive : PositiveCells setup mass X)
    (z : ValidDesign edge seen A y) (coeff : JointAction A label → ℝ) :
    let law := Law.ofPositiveFinite mass factorizes hread inj names positive
    loss coeff law z = JointFiniteProxy.adjustmentVariance mass.prob (obs X A) (obs X z.val)
      (coeff ∘ law.actionNames) (read ∘ X y) := by
  intro law
  have exactComparison := variance_of_pmf_is_adjustmentVariance mass (obs X A) (obs X z.val)
    (read ∘ X y) (coeff ∘ law.actionNames) (positive z)
    (momentsOfPositiveCells mass (obs X A) (obs X z.val) (read ∘ X y) (positive z))
  exact exactComparison

end NPAdjustment.JointCommonModel

#print axioms NPAdjustment.JointCommonModel.Law.ofPositiveFinite
#print axioms NPAdjustment.JointCommonModel.finite_loss_eq
