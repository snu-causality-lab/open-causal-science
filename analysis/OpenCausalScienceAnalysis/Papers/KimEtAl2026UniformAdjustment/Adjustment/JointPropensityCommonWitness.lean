import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointPropensityStrictGraph
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointPropensityScoreBridge

/-! The arbitrary-DAG strict propensity witness on the same finite
adjustment score used by the precision witness and the no-effect proxy. -/

namespace NPAdjustment.JointPropensity.Circuit

open CtfLean.MSeparation CtfLean.WorldTerms
open SequentialAdjustment SequentialAdjustment.Coordinates SequentialAdjustment.Graphical
open NPAdjustment.DagAdjustmentCompletion (dagView)
open NPAdjustment.JointPropensity.Relabel (coordinateRecord)
open NPAdjustment.JointFiniteProxy
open scoped BigOperators Classical

variable {V : Type} {g : Graph V} [Fintype V] [DecidableEq V]

/-- Starting from a d-connection, obtain an actual positive finite DAG law
and a strictly worse fine-adjustment variance measured by the common
finite score. The joint treatment alphabets and contrast are prescribed. -/
theorem strict_common_score_of_active_connection
    (A Z B : Finset V) (Alphabet : V → Type) [∀ v, Fintype (Alphabet v)]
    (twoTreatment : ∀ v ∈ A, Bool ↪ Alphabet v)
    (AZ : Disjoint A Z) (AB : Disjoint A B) (ZB : Disjoint Z B)
    (outcome : V) (outcomeOutside : ∀ v ∈ A ∪ Z ∪ B, ¬ Reach g.parent outcome v)
    (active : ∃ a ∈ A, ∃ b ∈ B, ActiveWalk (dagView g.parent) (fun v => v ∈ Z) a b)
    (coeff : Partial Alphabet A → ℝ) (nonzero : ∃ a, coeff a ≠ 0) :
    ∃ n : ℕ, ∃ witness : FiniteKernels g.parent (witnessDomain A Alphabet n),
      (∀ v row b, 0 < witness.probability v row b) ∧
      ∃ y : witnessDomain A Alphabet n outcome → ℝ,
        Function.Injective y ∧
        adjustmentVariance (witness.joint Finset.univ) (coordinateRecord A) (coordinateRecord Z)
          (fun a => coeff (actionAlphabet A Alphabet n a)) (y ∘ fun row => row outcome) <
        adjustmentVariance (witness.joint Finset.univ) (coordinateRecord A)
          (fun row => (coordinateRecord Z row, coordinateRecord B row))
          (fun a => coeff (actionAlphabet A Alphabet n a)) (y ∘ fun row => row outcome) := by
  obtain ⟨n, witness, positive, law, q, y, qtotal, _, yInjective, realized, strict⟩ :=
    strict_propensity_witness_of_active_connection (g := g) A Z B Alphabet twoTreatment
      AZ AB ZB outcome outcomeOutside active coeff nonzero
  let base : Values (witnessDomain A Alphabet n) := fun v =>
    if h : v ∈ A then witnessTreatment A Alphabet n v h (twoTreatment v h) false
    else witnessNonTreatment A Alphabet n v h (fun _ => false, fun _ => false)
  have normalized := witness.normalized_joint no_cycle base
  let : Nonempty (Partial (witnessDomain A Alphabet n) A) := ⟨coordinateRecord A base⟩
  let : Nonempty (Partial (witnessDomain A Alphabet n) B) := ⟨coordinateRecord B base⟩
  have recorded z d a b :
      (∑ row, if coordinateRecord Z row = z ∧ coordinateRecord B row = d ∧
        coordinateRecord A row = a ∧ row outcome = b then witness.joint Finset.univ row else 0) =
        law.cell z d a * q b := by
    have exactCell := realized z d a b
    unfold Smoothing.eventMass at exactCell
    convert exactCell using 1
    apply Finset.sum_congr rfl
    intro row _
    by_cases event : coordinateRecord Z row = z ∧ coordinateRecord B row = d ∧
        coordinateRecord A row = a ∧ row outcome = b <;> simp [event]
  have scores := ScoreBridge.treatmentTable_common_scores (witness.joint Finset.univ)
    (coordinateRecord A) (coordinateRecord Z) (fun row => row outcome) q law
    (coordinateRecord B) normalized qtotal recorded
    (fun a => coeff (actionAlphabet A Alphabet n a)) y
  refine ⟨n, witness, positive, y, yInjective, ?_⟩
  exact scores.1.trans_lt (strict.trans_eq scores.2.symm)

end NPAdjustment.JointPropensity.Circuit

#print axioms NPAdjustment.JointPropensity.Circuit.strict_common_score_of_active_connection
