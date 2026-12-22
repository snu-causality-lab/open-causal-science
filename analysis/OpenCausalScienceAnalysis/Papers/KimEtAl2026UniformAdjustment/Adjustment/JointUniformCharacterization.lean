import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointCommonModel

namespace NPAdjustment.JointCommonModel

open CtfLean.BowDownward
open NPAdjustment.JointFullGraphCharacterization NPAdjustment.JointGraphMoves
open NPAdjustment.HiddenTerminalCuts (Subset)
open NPAdjustment.OrdinaryProjectionAdapter (dag)

variable {n : ℕ} {edge : Rel (Fin n)} {seen A : Fin n → Prop} {y : Fin n}
  {label : Fin n → Type} {setup : Setup edge seen A y}

/-- Strict finite comparisons, expressed in the common law type. -/
structure StrictComparisons (setup : Setup edge seen A y) (coeff : JointAction A label → ℝ) : Prop where
  omitted : ∀ z : ValidDesign edge seen A y,
    ¬ Subset (Setup.rungeSet edge seen A y) z.val →
      ∃ law : Law setup label, loss coeff law (candidate setup) < loss coeff law z
  extra : ∀ z : ValidDesign edge seen A y,
    Subset (Setup.rungeSet edge seen A y) z.val →
    ¬ apart (dag edge) A (removed (Setup.rungeSet edge seen A y) z.val) (Setup.rungeSet edge seen A y) →
      ∃ law : Law setup label, loss coeff law (candidate setup) < loss coeff law z
  conditionI : ¬ JointConditionI.passes (Setup.projected edge seen) A y →
    ∃ (law : Law setup label) (z : ValidDesign edge seen A y),
      loss coeff law z < loss coeff law (candidate setup)
  conditionII : ¬ JointConditionI.passesII (Setup.projected edge seen) A y →
    ∃ law : Law setup label,
      loss coeff law ⟨Setup.ssrSet edge seen A y, setup.ssr_full_valid⟩ < loss coeff law (candidate setup)

private theorem comparison_facts (coeff : JointAction A label → ℝ)
    (strict : StrictComparisons setup coeff) :
    CandidateComparison (fun _ => True) candidateSuperset (loss (setup := setup) coeff) (candidate setup) where
  candidate_mem := ⟨fun {_} h => h, fun _ h => (h.2 h.1).elim⟩
  valid_of_mem := fun _ _ => trivial
  tie := fun _ hz law => loss_eq_of_candidateSuperset setup law hz coeff
  strict_outside := by
    classical
    intro z _ h
    by_cases contains : Subset (Setup.rungeSet edge seen A y) z.val
    · exact strict.extra z contains (fun e => h ⟨contains, e⟩)
    · exact strict.omitted z contains

private theorem condition_facts (coeff : JointAction A label → ℝ)
    (strict : StrictComparisons setup coeff) :
    ConditionComparison (fun _ => True) (loss (setup := setup) coeff) (candidate setup)
      (JointConditionI.passes (Setup.projected edge seen) A y)
      (JointConditionI.passesII (Setup.projected edge seen) A y) where
  sufficient := fun i ii => candidate_uniform_contrast setup i ii coeff
  witnessI := by
    intro h
    obtain ⟨p, z, cmp⟩ := strict.conditionI h
    exact ⟨p, z, trivial, cmp⟩
  witnessII := by
    intro h
    obtain ⟨p, cmp⟩ := strict.conditionII h
    exact ⟨p, ⟨Setup.ssrSet edge seen A y, setup.ssr_full_valid⟩, trivial, cmp⟩

/-- Fixed-contrast characterization conditional on the four strict
comparisons occurring within the common model. -/
theorem uniform_contrast_iff_of_strict_comparisons (coeff : JointAction A label → ℝ)
    (strict : StrictComparisons setup coeff) (z : ValidDesign edge seen A y) :
    UniformContrast setup coeff z ↔ candidateSuperset z ∧
      JointConditionI.passes (Setup.projected edge seen) A y ∧
      JointConditionI.passesII (Setup.projected edge seen) A y :=
  graphical_optimizer_collection (comparison_facts coeff strict) (condition_facts coeff strict) z

theorem uniform_means_iff_of_strict_comparisons [Nonempty (JointAction A label)]
    (strict : ∀ coeff : JointAction A label → ℝ, (∃ a, coeff a ≠ 0) → StrictComparisons setup coeff)
    (z : ValidDesign edge seen A y) : UniformMeans (label := label) setup z ↔ candidateSuperset z ∧
      JointConditionI.passes (Setup.projected edge seen) A y ∧
      JointConditionI.passesII (Setup.projected edge seen) A y := by
  classical
  have unit (a : JointAction A label) : ∃ b, (if b = a then (1 : ℝ) else 0) ≠ 0 :=
    ⟨a, by simp⟩
  constructor
  · intro all
    let a : JointAction A label := Classical.choice inferInstance
    exact (uniform_contrast_iff_of_strict_comparisons _ (strict _ (unit a)) z).mp (all a)
  · intro conditions a
    exact (uniform_contrast_iff_of_strict_comparisons _ (strict _ (unit a)) z).mpr conditions

end NPAdjustment.JointCommonModel

#print axioms NPAdjustment.JointCommonModel.uniform_contrast_iff_of_strict_comparisons
#print axioms NPAdjustment.JointCommonModel.uniform_means_iff_of_strict_comparisons
