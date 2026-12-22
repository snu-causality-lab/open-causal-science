import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointParityBoundary
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointParityObservedLaw

/-! Strict finite parity comparisons from the two graphical omission routes
use fixed treatment alphabets and one common positive law. -/

namespace NPAdjustment.JointParity

open CtfLean.WorldTerms NPAdjustment.FullDagRouting NPAdjustment.JointFiniteProxy
open NPAdjustment.JointOutcomeBoundary
open NPAdjustment.OrdinaryProjectionAdapter (projection)
open scoped BigOperators Classical

variable {Full : Type} {g : Graph Full} {vis : Full → Prop} {A good bad : Full → Prop}
variable {Value : Full → Type} {y : Obs vis}

abbrev ProjectedTreat (vis : Full → Prop) (A : Full → Prop) : Obs vis → Prop := fun x => A x.val

variable {Level : Subtype (ProjectedTreat vis A) → Type}

abbrev AssignmentComparison (Level : Subtype (ProjectedTreat vis A) → Type)
    (g : Graph Full) (good bad : Full → Prop) (y : Obs vis) :=
  ComparisonLayout g vis (AssignmentNoise (ProjectedTreat vis A) Level)
    (fun _ n => n.1) A good bad y

variable [Fintype Full] [DecidableEq Full] [Fintype (Obs vis)]
variable [Fintype (Subtype (ProjectedTreat vis A))] [DecidableEq (Subtype (ProjectedTreat vis A))]
variable [∀ t, Fintype (Level t)] [∀ x, Fintype (ActualAt (ProjectedTreat vis A) x)]

@[instance_reducible] noncomputable def comparisonSiteNoiseFintype
    (comparison : AssignmentComparison Level g good bad y) (x : Full) :
    Fintype (FullNoise (projectionRoutes comparison.certificate.forks)
      (AssignmentNoise (ProjectedTreat vis A) Level) (fun _ : Fin comparison.certificate.forkCount => Bool) x) := by
  classical
  let d := projectionRoutes comparison.certificate.forks
  by_cases seen : vis x
  · rw [fullNoise_visible d x seen]
    infer_instance
  · rw [fullNoise_hidden d x seen]
    infer_instance

@[instance_reducible] noncomputable def comparisonNoiseFintype
    (comparison : AssignmentComparison Level g good bad y) :
    Fintype (OriginalNoise comparison.certificate) := by
  let d := projectionRoutes comparison.certificate.forks
  letI (x : Full) : Fintype (FullNoise d (AssignmentNoise (ProjectedTreat vis A) Level)
      (fun _ : Fin comparison.certificate.forkCount => Bool) x) := comparisonSiteNoiseFintype comparison x
  change Fintype ((x : Full) → FullNoise d (AssignmentNoise (ProjectedTreat vis A) Level)
    (fun _ : Fin comparison.certificate.forkCount => Bool) x)
  infer_instance

/-- The same original-DAG positive assignment law witnesses a strict
variance disadvantage and provides all action cells at every supported
profile of any graphically valid observed adjustment set. -/
theorem strict_of_comparison (comparison : AssignmentComparison Level g good bad y)
    (encode : (x : Obs vis) → Bool → Value x.val) (decode : (x : Obs vis) → Value x.val → Bool)
    (encoded : ∀ x b, decode x (encode x b) = b)
    (encodeAction : (t : Subtype (ProjectedTreat vis A)) → Level t → Value t.val.val)
    (decodeAction : (t : Subtype (ProjectedTreat vis A)) → Value t.val.val → Level t)
    (actionDecoded : ∀ t a, decodeAction t (encodeAction t a) = a)
    (readY : Value y.val → ℝ) (outcomeDecoded : ∀ b, readY (encode y b) = Parity.spin b)
    (fixed : (x : Obs vis) → Value x.val)
    (t : Subtype (ProjectedTreat vis A)) (x z : Level t) (twoLevels : x ≠ z)
    (coeff : ((t : Subtype (ProjectedTreat vis A)) → Level t) → ℝ)
    (nonzero : ∃ a, coeff a ≠ 0) :
    letI := comparisonNoiseFintype comparison
    ∃ prior : (t : Subtype (ProjectedTreat vis A)) → Level t → ℝ,
      (∀ t a, 0 < prior t a) ∧ (∀ t, ∑ a, prior t a = 1) ∧
      let mass := originalMass comparison.certificate prior
      let row := factualRow comparison.certificate encode decode encodeAction fixed
      let act := fun noise t => decodeAction t (row noise t.val)
      let result := fun noise => readY (row noise y)
      let covars (selected : Full → Prop) (noise : OriginalNoise comparison.certificate)
          (v : {v : Obs vis // selected v.val}) := row noise v.val
      (∑ noise, mass noise) = 1 ∧ (∀ noise, 0 < mass noise) ∧
      (∀ selected, valid (projection g.parent vis) A y.val selected →
        ∀ a factual, 0 < cellMass mass act (covars selected) a (covars selected factual)) ∧
      adjustmentVariance mass act (covars good) coeff result <
        adjustmentVariance mass act (covars bad) coeff result := by
  classical
  let : Fintype (OriginalNoise comparison.certificate) := comparisonNoiseFintype comparison
  let : Fintype (CanonicalState vis (AssignmentNoise (ProjectedTreat vis A) Level)
      (fun _ : Fin comparison.certificate.forkCount => Bool)) := inferInstance
  obtain ⟨prior, positive, normalized, strict⟩ := original_graph_strict_precision
    comparison.certificate encode decode encoded encodeAction decodeAction actionDecoded
    readY outcomeDecoded fixed comparison.treatmentOutside (fun x => good x.val) (fun x => bad x.val)
    comparison.noTreatment comparison.noSuffix comparison.allGood 0 comparison.missing t x z twoLevels
    coeff nonzero
  exact ⟨prior, positive, normalized, originalMass_normalized comparison.certificate prior normalized,
    originalMass_positive comparison.certificate prior positive, by
      intro selected adjusts a factual
      exact original_action_cell_positive comparison.certificate prior positive encode decode encoded
        encodeAction decodeAction actionDecoded fixed comparison.treatmentOutside
        (fun v => selected v.val) (fun v h ha =>
          source_outside_allowed (g := projection g.parent vis) (target := y.val)
            (a := v.val) ha (adjusts.1 h))
        (comparison.valid_noSuffix adjusts) a factual,
    strict⟩

end NPAdjustment.JointParity

#print axioms NPAdjustment.JointParity.strict_of_comparison
