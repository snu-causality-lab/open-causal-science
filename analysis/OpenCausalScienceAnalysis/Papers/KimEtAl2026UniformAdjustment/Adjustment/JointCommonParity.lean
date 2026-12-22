import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointParityMeasuredLaw
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointParityObservedNames
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointParityRelabel
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointFiniteModelAdmission

/-! Strict parity comparisons are witnessed inside the common
nonparametric model, with the prescribed treatment alphabets. -/

namespace NPAdjustment.JointParity

open CtfLean.BowDownward CtfLean.WorldTerms NPAdjustment.FullDagRouting
open MeasureTheory Adjustment.GlobalMarkov
open NPAdjustment.JointFullGraphCharacterization NPAdjustment.JointCommonModel
open NPAdjustment.JointObservedVariance NPAdjustment.GlobalMarkovLink
open NPAdjustment.JointFiniteProxy NPAdjustment.JointFiniteMeasure NPAdjustment.JointOutcomeBoundary
open NPAdjustment.JointKernelMarkov
open scoped Classical BigOperators

variable {n : ℕ} {edge : Rel (Fin n)} {seen A : Fin n → Prop} {y : Fin n}
variable {label : Fin n → Type} [∀ v, Fintype (label v)]

abbrev setupWorldGraph (setup : Setup edge seen A y) : Graph (Fin n) :=
  ⟨edge, setup.rank, setup.ranked⟩

@[instance_reducible] private noncomputable def finiteValue {Root : Type}
    [Fintype Root] [Fintype (Obs seen)]
    {g : Graph (Fin n)} (d : Routes g seen Root) (i : Fin n) :
    Fintype (FullValue d (witnessAlphabet A label) (fun _ : Root => Bool) i) := by
  classical
  by_cases observed : seen i
  · rw [fullValue_visible d i observed]
    infer_instance
  · rw [fullValue_hidden d i observed]
    let (q : Token seen Root) :
        Fintype (Message seen (witnessAlphabet A label) (fun _ : Root => Bool) q) := by
      cases q with
      | inl v =>
        change Fintype (witnessAlphabet A label v.val)
        infer_instance
      | inr _ =>
        change Fintype Bool
        infer_instance
    unfold TupleAt
    infer_instance

private def fullActionNames {E : Fin n → Type} (visible : ∀ v, A v → seen v)
    (names : ∀ t : Subtype A, E t.val ≃ label t.val) :
    Coords E (mask A) ≃ ((t : Subtype (ProjectedTreat seen A)) → label t.val.val) where
  toFun a t := names ⟨t.val.val, t.property⟩ (a ⟨t.val.val, mask_true.mpr t.property⟩)
  invFun a t := (names ⟨t.val, mask_true.mp t.property⟩).symm
    (a ⟨⟨t.val, visible t.val (mask_true.mp t.property)⟩, mask_true.mp t.property⟩)
  left_inv _ := by
    funext t
    exact (names ⟨t.val, mask_true.mp t.property⟩).symm_apply_apply _
  right_inv _ := by
    funext t
    exact (names ⟨t.val.val, t.property⟩).apply_symm_apply _

set_option maxHeartbeats 1500000 in
/-- Extend the graph-derived parity comparison to one law in the same
common model that defines all uniform adjustment comparisons. -/
theorem common_strict_of_comparison (setup : Setup edge seen A y)
    (good bad : ValidDesign edge seen A y)
    (comparison : AssignmentComparison (A := A) (fun t => label t.val.val)
      (setupWorldGraph setup) good.val bad.val ⟨y, setup.targetObserved⟩)
    (two : ∀ v, A v → Bool ↪ label v) (treatmentExists : ∃ v, A v)
    (coeff : JointAction A label → ℝ) (nonzero : ∃ a, coeff a ≠ 0) :
    ∃ law : Law setup label, loss coeff law good < loss coeff law bad := by
  classical
  let y' : Obs seen := ⟨y, setup.targetObserved⟩
  let cert := comparison.certificate
  let d := projectionRoutes cert.forks
  let N := OriginalSiteNoise cert
  let E := OriginalSiteValue (Value := witnessAlphabet A label) cert
  let level := fun t : Subtype (ProjectedTreat seen A) => label t.val.val
  let : ∀ i, Fintype (N i) := comparisonSiteNoiseFintype comparison
  let : ∀ i, Fintype (E i) := finiteValue d
  let : ∀ i, MeasurableSpace (N i) := fun _ => ⊤
  let : ∀ i, DiscreteMeasurableSpace (N i) :=
    fun _ => inferInstanceAs (@DiscreteMeasurableSpace _ ⊤)
  let : ∀ i, StandardBorelSpace (N i) := fun _ => inferInstance
  let : ∀ i, MeasurableSpace (E i) := fun _ => ⊤
  let : ∀ i, DiscreteMeasurableSpace (E i) :=
    fun _ => inferInstanceAs (@DiscreteMeasurableSpace _ ⊤)
  let : ∀ i, StandardBorelSpace (E i) := fun _ => inferInstance
  let labelNames := observedActionNames label setup.sourcesObserved
  let weigh := coeff ∘ labelNames
  have weigh_nonzero : ∃ a, weigh a ≠ 0 := by
    obtain ⟨a, ha⟩ := nonzero
    exact ⟨labelNames.symm a, by simpa [weigh] using ha⟩
  let base := Classical.choose weigh_nonzero
  let baseNoise := groupNoise d (sampleState (ProjectedTreat seen A) level base (fun _ => false))
  let : ∀ i, Nonempty (N i) := fun i => ⟨baseNoise i⟩
  let enc (v : Obs seen) (b : Bool) := witnessEncode label two v b
  let dec := witnessDecode (vis := seen) label two
  let encA := fun t : Subtype (ProjectedTreat seen A) => treatmentAlphabet label t.val.val t.property
  let decA := fun t : Subtype (ProjectedTreat seen A) => (encA t).symm
  let fixed (v : Obs seen) := enc v false
  let read := witnessOutcome label two y'
  let model := cert.layout.model enc dec (experimentFallback (fun t a => encA t a) fixed)
  let X := routedObservations model
  let : ∀ i, Nonempty (E i) := fun i => ⟨X i baseNoise⟩
  obtain ⟨j, hj⟩ := treatmentExists
  let t : Subtype (ProjectedTreat seen A) := ⟨⟨j, setup.sourcesObserved j hj⟩, hj⟩
  have levels : two j hj false ≠ two j hj true :=
    fun equal => Bool.false_ne_true ((two j hj).injective equal)
  obtain ⟨prior, positive, normalized, _, _, allPositive, strict⟩ :=
    strict_of_comparison comparison enc dec (witnessDecode_encode label two) (fun t a => encA t a)
      (fun t a => decA t a) (fun t a => (encA t).symm_apply_apply a) read
      (witnessOutcome_encode label two y') fixed t (two j hj false) (two j hj true) levels weigh weigh_nonzero
  let probability := originalProbability cert prior positive normalized
  have kernels : ParentKernelLaw probability.measure (toDAG edge setup.rank setup.ranked) X :=
    (original_parentKernelLaw cert prior positive normalized enc dec (fun t a => encA t a) fixed).1
  let row := factualRow cert enc dec (fun t a => encA t a) fixed
  let oldAct := fun noise t => decA t (row noise t.val)
  let oldCov (z : ValidDesign edge seen A y) (noise : OriginalNoise cert)
      (v : {v : Obs seen // z.val v.val}) := row noise v.val
  let names (v : Subtype A) : E v.val ≃ label v.val :=
    (Equiv.cast (fullValue_visible d v.val (setup.sourcesObserved v.val v.property))).trans
      (treatmentAlphabet label v.val v.property).symm
  let rename := fullActionNames setup.sourcesObserved names
  have act_eq : rename ∘ obs X A = oldAct := by
    funext noise t
    unfold oldAct row
    rw [factualRow, routed_observed_read]
    rfl
  have cov_eq (z : ValidDesign edge seen A y) (u v : OriginalNoise cert) :
      oldCov z u = oldCov z v ↔ obs X z.val u = obs X z.val v :=
    (routed_observed_partition model z.val z.property.1 u v).symm
  have allCells : PositiveCells setup probability X := by
    intro z a u
    have hz := (setup.observed_valid_iff_projected z.property.1).mp z.property
    have cell := allPositive z.val hz (rename a) u
    change 0 < cellMass probability.prob oldAct (oldCov z) (rename a) (oldCov z u) at cell
    rw [cellMass_same_partition _ _ _ _ (cov_eq z), ← act_eq, ← cellMass_relabel_action rename] at cell
    exact cell
  let readFull : E y → ℝ := read ∘ cast (fullValue_visible d y setup.targetObserved)
  have outcome_eq : readFull ∘ X y = fun noise => read (row noise y') := by
    funext u
    change read (cast (fullValue_visible d y setup.targetObserved) (X y u)) =
      read (observedOutput model u (fun _ => none) y')
    rw [routed_observed_read]
  have readMeas : Measurable readFull := measurable_of_countable _
  have readInj : Function.Injective readFull :=
    (witnessOutcome_injective label two y' setup.target_not_source).comp (Equiv.cast _).injective
  let law := Law.ofPositiveFinite probability kernels readMeas readInj names allCells
  have exactLoss (z : ValidDesign edge seen A y) :
      loss coeff law z = adjustmentVariance probability.prob oldAct (oldCov z) weigh
        (fun noise => read (row noise y')) := by
    calc
      _ = adjustmentVariance probability.prob (obs X A) (obs X z.val)
          (weigh ∘ rename) (readFull ∘ X y) :=
        finite_loss_eq probability kernels readMeas readInj names allCells z coeff
      _ = _ := by
        rw [adjustmentVariance_relabel_action rename, act_eq, outcome_eq]
        exact finite_variance_same_partition _ _ _ _ _ _ (fun u v => (cov_eq z u v).symm)
  exact ⟨law, by rw [exactLoss good, exactLoss bad]; exact strict⟩

/-- A valid adjustment set omitting a Runge member is strictly worse on a
law with the treatment alphabets fixed before the comparison. -/
theorem common_omitted_strict (setup : Setup edge seen A y)
    (z : ValidDesign edge seen A y)
    (missing : ¬ NPAdjustment.HiddenTerminalCuts.Subset (Setup.rungeSet edge seen A y) z.val)
    (two : ∀ v, A v → Bool ↪ label v) (treatmentExists : ∃ v, A v)
    (coeff : JointAction A label → ℝ) (nonzero : ∃ a, coeff a ≠ 0) :
    ∃ law : Law setup label, loss coeff law (candidate setup) < loss coeff law z := by
  classical
  have find : ∃ v, Setup.rungeSet edge seen A y v ∧ ¬ z.val v := by
    by_contra no
    apply missing
    intro v hv
    by_contra notSelected
    exact no ⟨v, hv, notSelected⟩
  obtain ⟨v, hv, hz⟩ := find
  obtain ⟨comparison⟩ := comparison_layout_missing_runge (g := setupWorldGraph setup)
    (y := ⟨y, setup.targetObserved⟩) setup.target_not_source setup.projected_root
    ((setup.observed_valid_iff_projected z.property.1).mp z.property) hv hz
    (Noise := AssignmentNoise (ProjectedTreat seen A) (fun t => label t.val.val)) (fun _ noise => noise.1)
  exact common_strict_of_comparison setup (candidate setup) z comparison two treatmentExists coeff nonzero

/-- Failure of Condition I supplies a valid adjustment set strictly
preferred to the Runge candidate in the same common model. -/
theorem common_conditionI_strict (setup : Setup edge seen A y)
    (failed : ¬ NPAdjustment.JointConditionI.passes (Setup.projected edge seen) A y)
    (two : ∀ v, A v → Bool ↪ label v) (treatmentExists : ∃ v, A v)
    (coeff : JointAction A label → ℝ) (nonzero : ∃ a, coeff a ≠ 0) :
    ∃ (law : Law setup label) (z : ValidDesign edge seen A y),
      loss coeff law z < loss coeff law (candidate setup) := by
  have actual : NPAdjustment.JointConditionIObserved.observedFailure edge seen A y := by
    by_contra notFound
    exact failed ((NPAdjustment.JointConditionIObserved.passes_iff_no_observed_failure edge seen A y).mpr notFound)
  obtain ⟨selected, valid, seenSelected, ⟨comparison⟩⟩ :=
    comparison_layout_condition_I (g := setupWorldGraph setup) (y := ⟨y, setup.targetObserved⟩)
      setup.target_not_source setup.projected_root actual
      (Noise := AssignmentNoise (ProjectedTreat seen A) (fun t => label t.val.val)) (fun _ noise => noise.1)
  let z : ValidDesign edge seen A y :=
    ⟨selected, (setup.observed_valid_iff_projected seenSelected).mpr valid⟩
  obtain ⟨law, cmp⟩ :=
    common_strict_of_comparison setup z (candidate setup) comparison two treatmentExists coeff nonzero
  exact ⟨law, z, cmp⟩

end NPAdjustment.JointParity

#print axioms NPAdjustment.JointParity.common_strict_of_comparison
#print axioms NPAdjustment.JointParity.common_omitted_strict
#print axioms NPAdjustment.JointParity.common_conditionI_strict
