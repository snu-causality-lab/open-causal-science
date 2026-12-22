import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointFullGraphCharacterization
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointKernelMarkov
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointSufficiency

/-! Observational variance comparisons for the arbitrary finite joint
intervention in the original DAG with hidden vertices. -/

namespace NPAdjustment.JointProperOutcomeVariance

open MeasureTheory ProbabilityTheory
open CtfLean.BowDownward CtfLean.MSeparation
open OpenCausalScience.Probability Adjustment.GlobalMarkov
open NPAdjustment.DagAdjustmentCompletion NPAdjustment.GlobalMarkovLink
open NPAdjustment.OrdinaryProjectionAdapter (dag)
open NPAdjustment.JointFullGraphCharacterization
open NPAdjustment.JointObservedVariance NPAdjustment.JointVarianceMoves
open NPAdjustment.JointGraphMoves NPAdjustment.JointKernelMarkov
open NPAdjustment.ConditionII (Difference)
open NPAdjustment.HiddenTerminalCuts (Subset)

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {n : ℕ} {E : Fin n → Type*} [∀ i, MeasurableSpace (E i)]
  [∀ i, StandardBorelSpace (E i)] [∀ i, Nonempty (E i)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ∀ i, Ω → E i}
  {edge : Rel (Fin n)} {observed A Z : Fin n → Prop} {y : Fin n}
  [Fintype (Coords E (mask A))] {read : E y → ℝ}

theorem original_graphMarkov {rank : Fin n → ℕ}
    {ranked : ∀ {u v}, edge u v → rank u < rank v}
    (law : ParentKernelLaw μ (toDAG edge rank ranked) X) : graphMarkov μ X law.measurable (dag edge) := by
  intro a d c ac ad dc sep
  exact JointKernelMarkov.condIndep_of_separation law ac ad dc sep

/-- Conditions I and II imply the candidate's comparison for each law on the
original DAG and each coefficient row. Fixing the row gives the fixed
contrast, and taking all coordinate rows gives all joint-action means. -/
theorem projected_candidate_loss_le (setup : Setup edge observed A y)
    (law : ParentKernelLaw μ (toDAG edge setup.rank setup.ranked) X) (hread : Measurable read)
    (moments : CommonMoments μ X A (read ∘ X y) (observedValid edge observed A y))
    (hZ : observedValid edge observed A y Z)
    (hI : JointConditionI.passes (Setup.projected edge observed) A y)
    (hII : JointConditionI.passesII (Setup.projected edge observed) A y)
    (coeff : Coords E (mask A) → ℝ) :
    (moments.moments _ setup.runge_full_valid).loss coeff ≤ (moments.moments Z hZ).loss coeff :=
  JointSufficiency.score_le_of_comparisons law.measurable hread (original_graphMarkov law) moments
    setup.target_not_source (fun _ valid => Setup.no_source_in_adjustment valid)
    (fun _ valid => setup.no_outcome_in_adjustment valid) hZ setup.runge_full_valid
    (setup.sufficient_comparisons hZ hI hII) coeff

/-- A valid superset with treatment-separated extras has the very same
influence function at each law on the original DAG. -/
theorem superset_score_eq (setup : Setup edge observed A y)
    (law : ParentKernelLaw μ (toDAG edge setup.rank setup.ranked) X) (hread : Measurable read)
    (moments : CommonMoments μ X A (read ∘ X y) (observedValid edge observed A y))
    (hZ : observedValid edge observed A y Z)
    (contains : Subset (Setup.rungeSet edge observed A y) Z)
    (extras : apart (dag edge) A (removed (Setup.rungeSet edge observed A y) Z)
      (Setup.rungeSet edge observed A y)) (coeff : Coords E (mask A) → ℝ) :
    (moments.moments Z hZ).score coeff =ᵐ[μ] (moments.moments _ setup.runge_full_valid).score coeff := by
  classical
  let O := Setup.rungeSet edge observed A y
  let D := removed O Z
  let U := @NPAdjustment.ConditionII.Union (Fin n)
  have own := setup.runge_full_valid
  have partitionEq : U O D = Z := by
    funext q
    apply propext
    refine ⟨?_, ?_⟩
    · rintro (o | d)
      · exact contains o
      · exact d.1
    · intro z
      by_cases o : O q
      · exact .inl o
      · exact .inr ⟨z, o⟩
  have hOD : observedValid edge observed A y (U O D) := partitionEq.symm ▸ hZ
  have result := score_eq_of_separated_superset law.measurable hread (original_graphMarkov law) moments
    (Setup.no_source_in_adjustment own)
    (fun a ha hd => Setup.no_source_in_adjustment hZ a ha hd.1)
    (fun _ hd => hd.2) (fun hy => hy.elim setup.target_not_source (setup.no_outcome_in_adjustment own))
    (fun hy => setup.no_outcome_in_adjustment hZ hy.1)
    (fun a ha d hd => extras d hd a ha) (setup.superset_outcome_separated hZ contains extras)
    own hOD coeff
  have transport {B C : Fin n → Prop} (eq : B = C)
      (b : observedValid edge observed A y B) (c : observedValid edge observed A y C) :
      (moments.moments B b).score coeff = (moments.moments C c).score coeff := by
    subst C
    rfl
  exact transport partitionEq hOD hZ ▸ result

end NPAdjustment.JointProperOutcomeVariance

#print axioms NPAdjustment.JointProperOutcomeVariance.projected_candidate_loss_le
#print axioms NPAdjustment.JointProperOutcomeVariance.superset_score_eq
