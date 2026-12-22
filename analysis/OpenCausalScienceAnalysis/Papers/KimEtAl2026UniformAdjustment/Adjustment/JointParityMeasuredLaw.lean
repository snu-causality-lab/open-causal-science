import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointParityObservedLaw
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointParityMarkov

/-! The strict parity law on original observed variables is the readout of
a full DAG with an actual parent-kernel factorization on the same measure. -/

namespace NPAdjustment.JointParity

open CtfLean.WorldTerms NPAdjustment.FullDagRouting
open NPAdjustment.JointFiniteMeasure NPAdjustment.JointKernelMarkov
open MeasureTheory
open scoped BigOperators Classical

variable {n : ℕ} {g : Graph (Fin n)} {vis : Fin n → Prop} {Value : Fin n → Type}
variable {Treat : Obs vis → Prop} {Level : Subtype Treat → Type}
variable {r w y : Obs vis} {inside : List (Obs vis)}
variable (certificate : ProjectedLayout g vis (AssignmentNoise Treat Level)
  (fun _ noise => noise.1) r w y inside)

abbrev OriginalSiteNoise (i : Fin n) :=
  FullNoise (projectionRoutes certificate.forks) (AssignmentNoise Treat Level)
    (fun _ : Fin certificate.forkCount => Bool) i

abbrev OriginalSiteValue (i : Fin n) :=
  FullValue (projectionRoutes certificate.forks) Value
    (fun _ : Fin certificate.forkCount => Bool) i

variable [Fintype (Obs vis)] [Fintype (Subtype Treat)] [DecidableEq (Subtype Treat)]
variable [∀ t, Fintype (Level t)] [∀ i, Fintype (ActualAt Treat i)]
variable [Fintype (CanonicalState vis (AssignmentNoise Treat Level)
  (fun _ : Fin certificate.forkCount => Bool))]
variable [∀ i, Fintype (OriginalSiteNoise certificate i)]
variable [∀ i, MeasurableSpace (OriginalSiteNoise certificate i)]
variable [∀ i, MeasurableSingletonClass (OriginalSiteNoise certificate i)]

noncomputable def originalProbability (prior : (t : Subtype Treat) → Level t → ℝ)
    (positive : ∀ t a, 0 < prior t a) (normalized : ∀ t, ∑ a, prior t a = 1) :
    Mass (OriginalNoise certificate) :=
  ⟨originalMass certificate prior, originalMass_positive certificate prior positive,
    originalMass_normalized certificate prior normalized⟩

variable [∀ i, Nonempty (OriginalSiteNoise certificate i)]
variable [∀ i, StandardBorelSpace (OriginalSiteNoise certificate i)]
variable [∀ i, Fintype (OriginalSiteValue (Value := Value) certificate i)]
variable [∀ i, Nonempty (OriginalSiteValue (Value := Value) certificate i)]
variable [∀ i, MeasurableSpace (OriginalSiteValue (Value := Value) certificate i)]
variable [∀ i, MeasurableSingletonClass (OriginalSiteValue (Value := Value) certificate i)]
variable [∀ i, StandardBorelSpace (OriginalSiteValue (Value := Value) certificate i)]

/-- The full law that generates the factual row satisfies the original
graph's parent-kernel factorization. Its probabilities and observed
values are exactly those of the finite variance comparison. -/
theorem original_parentKernelLaw
    (prior : (t : Subtype Treat) → Level t → ℝ)
    (positive : ∀ t a, 0 < prior t a) (normalized : ∀ t, ∑ a, prior t a = 1)
    (encode : (v : Obs vis) → Bool → Value v.val) (decode : (v : Obs vis) → Value v.val → Bool)
    (encodeAction : (t : Subtype Treat) → Level t → Value t.val.val)
    (fixed : (v : Obs vis) → Value v.val) :
    let probability := originalProbability certificate prior positive normalized
    let model := certificate.layout.model encode decode (experimentFallback encodeAction fixed)
    ParentKernelLaw probability.measure (routedDag g) (routedObservations model) ∧
      ∀ state v, factualRow certificate encode decode encodeAction fixed state v =
        cast (fullValue_visible (projectionRoutes certificate.forks) v.val v.property)
          (routedObservations model v.val state) := by
  dsimp only
  let d := projectionRoutes certificate.forks
  let weight := fullNoiseWeight d (tokenWeight Treat Level prior)
  exact ⟨routed_parentKernelLaw _ (originalProbability certificate prior positive normalized)
      weight (originalLocalMass_positive certificate prior positive) (fun _ => rfl),
    routed_observed_read _⟩

end NPAdjustment.JointParity

#print axioms NPAdjustment.JointParity.original_parentKernelLaw
