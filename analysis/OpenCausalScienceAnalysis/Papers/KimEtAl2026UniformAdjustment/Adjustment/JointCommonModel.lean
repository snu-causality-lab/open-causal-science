import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointProperOutcomeVariance
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.UniformOptima

/-! A common DAG model with fixed coordinatewise treatment alphabets.
Covariate and hidden state spaces range over standard Borel spaces. -/

namespace NPAdjustment.JointCommonModel

open MeasureTheory ProbabilityTheory
open CtfLean.BowDownward
open OpenCausalScience.Probability Adjustment.GlobalMarkov
open NPAdjustment.DagAdjustmentCompletion NPAdjustment.GlobalMarkovLink
open NPAdjustment.JointFullGraphCharacterization
open NPAdjustment.JointObservedVariance NPAdjustment.JointVarianceMoves
open NPAdjustment.JointProperOutcomeVariance NPAdjustment.JointKernelMarkov
open NPAdjustment.HiddenTerminalCuts (Subset)
open NPAdjustment.OrdinaryProjectionAdapter (dag)
open NPAdjustment.JointGraphMoves

variable {n : ℕ} {edge : Rel (Fin n)} {seen A : Fin n → Prop} {y : Fin n}

def JointAction (A : Fin n → Prop) (label : Fin n → Type) : Type := (v : Subtype A) → label v.val

/-- Each model point includes the actual full-DAG law and one common
all-design moment domain. The treatment labels are specified independently
at every treated vertex before a law is selected. -/
structure Law (setup : Setup edge seen A y) (label : Fin n → Type) where
  Sample : Type
  [sampleMeasurable : MeasurableSpace Sample]
  [sampleBorel : StandardBorelSpace Sample]
  State : Fin n → Type
  [stateMeasurable : ∀ i, MeasurableSpace (State i)]
  [stateBorel : ∀ i, StandardBorelSpace (State i)]
  [stateNonempty : ∀ i, Nonempty (State i)]
  μ : Measure Sample
  [probability : IsProbabilityMeasure μ]
  X : ∀ i, Sample → State i
  factorizes : ParentKernelLaw μ (toDAG edge setup.rank setup.ranked) X
  outcome : State y → ℝ
  outcomeMeasurable : Measurable outcome
  outcomeInjective : Function.Injective outcome
  treatmentNames : ∀ (v : Subtype A), State v.val ≃ label v.val
  [finiteTreatment : Fintype (Coords State (mask A))]
  moments : CommonMoments μ X A (outcome ∘ X y) (observedValid edge seen A y)

attribute [instance] Law.sampleMeasurable Law.sampleBorel Law.stateMeasurable
  Law.stateBorel Law.stateNonempty Law.probability Law.finiteTreatment

namespace Law

variable {setup : Setup edge seen A y} {label : Fin n → Type}

noncomputable def actionNames (law : Law setup label) : Coords law.State (mask A) ≃ JointAction A label where
  toFun t v := law.treatmentNames v (t ⟨v.val, mask_true.mpr v.property⟩)
  invFun a v := (law.treatmentNames ⟨v.val, mask_true.mp v.property⟩).symm
    (a ⟨v.val, mask_true.mp v.property⟩)
  left_inv t := by
    funext v
    exact (law.treatmentNames ⟨v.val, mask_true.mp v.property⟩).symm_apply_apply (t v)
  right_inv t := by
    funext v
    exact (law.treatmentNames v).apply_symm_apply (t v)

end Law

abbrev ValidDesign (edge : Rel (Fin n)) (seen A : Fin n → Prop) (y : Fin n) :=
  {Z : Fin n → Prop // observedValid edge seen A y Z}

variable {setup : Setup edge seen A y} {label : Fin n → Type}

noncomputable def loss (coeff : JointAction A label → ℝ)
    (law : Law setup label) (z : ValidDesign edge seen A y) : ℝ :=
  (law.moments.moments z.val z.property).loss (coeff ∘ law.actionNames)

noncomputable def candidate (setup : Setup edge seen A y) : ValidDesign edge seen A y :=
  ⟨Setup.rungeSet edge seen A y, setup.runge_full_valid⟩

/-- Nonparametric uniform minimization for a coefficient row fixed before
the common-model distribution is selected. -/
def UniformContrast (setup : Setup edge seen A y) (coeff : JointAction A label → ℝ)
    (z : ValidDesign edge seen A y) : Prop :=
  Uniform (fun _ => True) (loss (setup := setup) coeff) z

/-- For joint action means the same set is chosen before both the law and
the joint assignment. -/
def UniformMeans (setup : Setup edge seen A y) (z : ValidDesign edge seen A y) : Prop := by
  classical
  exact ∀ a : JointAction A label, UniformContrast setup (fun b => if b = a then 1 else 0) z

theorem candidate_uniform_contrast (setup : Setup edge seen A y)
    (conditionI : JointConditionI.passes (Setup.projected edge seen) A y)
    (conditionII : JointConditionI.passesII (Setup.projected edge seen) A y)
    (coeff : JointAction A label → ℝ) : UniformContrast setup coeff (candidate setup) := by
  refine ⟨trivial, ?_⟩
  intro law z _
  exact projected_candidate_loss_le setup law.factorizes law.outcomeMeasurable law.moments
    z.property conditionI conditionII (coeff ∘ law.actionNames)

theorem candidate_uniform_means (setup : Setup edge seen A y)
    (conditionI : JointConditionI.passes (Setup.projected edge seen) A y)
    (conditionII : JointConditionI.passesII (Setup.projected edge seen) A y) :
    UniformMeans (label := label) setup (candidate setup) := by
  intro a
  exact candidate_uniform_contrast setup conditionI conditionII _

def candidateSuperset (z : ValidDesign edge seen A y) : Prop :=
  let O := Setup.rungeSet edge seen A y
  Subset O z.val ∧ apart (dag edge) A (removed O z.val) O

theorem loss_eq_of_candidateSuperset (setup : Setup edge seen A y) (law : Law setup label)
    {z : ValidDesign edge seen A y} (isSuperset : candidateSuperset z)
    (coeff : JointAction A label → ℝ) : loss coeff law z = loss coeff law (candidate setup) := by
  exact variance_congr (superset_score_eq setup law.factorizes law.outcomeMeasurable
    law.moments z.property isSuperset.1 isSuperset.2 (coeff ∘ law.actionNames))

end NPAdjustment.JointCommonModel

#print axioms NPAdjustment.JointCommonModel.candidate_uniform_contrast
#print axioms NPAdjustment.JointCommonModel.candidate_uniform_means
#print axioms NPAdjustment.JointCommonModel.loss_eq_of_candidateSuperset
