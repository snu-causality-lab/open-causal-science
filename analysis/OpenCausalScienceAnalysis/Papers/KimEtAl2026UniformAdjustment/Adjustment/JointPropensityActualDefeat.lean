import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointPropensityMarginals
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointPropensityRelabelRecord
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointPropensityGeneralOutcome

/-! End-to-end finite statistical witness: retarget the observed dependence,
reset the outcome, and compare the actual nested-adjustment influence
variances of that positive full-DAG law. -/

namespace NPAdjustment.JointPropensity

open SequentialAdjustment SequentialAdjustment.Coordinates SequentialAdjustment.Graphical
open Marginals Relabel Reset DAG
open scoped BigOperators Classical

variable {V : Type*} {D : V → Type*} {G : Arrow V}
variable [Fintype V] [DecidableEq V] [∀ v, Fintype (D v)]

private def liftReset (outcome : V) (K : FiniteKernels (noIncomingAt G outcome) D) :
    FiniteKernels G D where
  probability := K.probability
  parentLocal := fun v x y agree => K.parentLocal v x y (fun p e => agree p e.1)
  normalizes := K.normalizes

/-- The strict comparison is witnessed by a positive kernel system on the
original DAG and by its exact recorded law. The target action may be
selected from the support of any fixed nonzero contrast. -/
theorem actual_strict_defeat_of_recorded_determinant
    (K : FiniteKernels G D) (positive : ∀ v row b, 0 < K.probability v row b)
    (acyclic : ∀ v, ¬ Directed G v v) (A Z B : Finset V)
    (AZ : Disjoint A Z) (AB : Disjoint A B) (ZB : Disjoint Z B)
    (observedRegion : Finset V) (ancestral : Ancestral G (observedRegion : Set V))
    (Aobs : A ⊆ observedRegion) (Zobs : Z ⊆ observedRegion) (Bobs : B ⊆ observedRegion)
    (outcome : V) (outside : outcome ∉ observedRegion)
    (q y : D outcome → ℝ) (qtotal : ∑ b, q b = 1) (qpos : ∀ b, 0 < q b)
    (nonconstant : ∃ b c, y b ≠ y c) (base : Values D)
    (z : Partial D Z) (d : Partial D B) (a target : Partial D A) (coeff : Partial D A → ℝ)
    (nonzero : coeff target ≠ 0)
    (difference : Smoothing.eventMass K
      (fun row => coordinateRecord Z row = z ∧ coordinateRecord B row = d ∧ coordinateRecord A row = a) *
        Smoothing.eventMass K (fun row => coordinateRecord Z row = z) ≠
      Smoothing.eventMass K (fun row => coordinateRecord Z row = z ∧ coordinateRecord B row = d) *
        Smoothing.eventMass K (fun row => coordinateRecord Z row = z ∧ coordinateRecord A row = a)) :
    ∃ witness : FiniteKernels G D, (∀ v row b, 0 < witness.probability v row b) ∧
      ∃ law : TreatmentTable (Partial D Z) (Partial D B) (Partial D A),
        (∀ z d a b, Smoothing.eventMass witness (fun row => coordinateRecord Z row = z ∧
          coordinateRecord B row = d ∧ coordinateRecord A row = a ∧ row outcome = b) =
          law.cell z d a * q b) ∧
        law.independentCoarseVariance coeff q y < law.independentFineVariance coeff q y := by
  obtain ⟨retargeted, retainedPositive, retargetedDet⟩ := retarget_recorded_determinant K positive A Z B AZ AB
    z d a target difference
  let read := fun row : Values D => (coordinateRecord Z row, coordinateRecord B row, coordinateRecord A row)
  have onto : Function.Surjective read := disjoint_readout_onto Z B A ZB AZ.symm AB.symm base
  let law := tableOfKernels retargeted acyclic read onto retainedPositive base
  have det : law.cell z d target * law.coarseMass z ≠
      law.fineMass z d * (∑ k, law.cell z k target) :=
    table_determinant retargeted acyclic (coordinateRecord Z) (coordinateRecord B) (coordinateRecord A)
      onto retainedPositive base z d target retargetedDet
  have readLocal : Local observedRegion read := by
    intro x x' agree
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext v
      exact agree v.val (Zobs v.property)
    · funext v
      exact agree v.val (Bobs v.property)
    · funext v
      exact agree v.val (Aobs v.property)
  let reset := independentOutcome retargeted outcome q qtotal
  let : Nonempty (Partial D B) := ⟨d⟩
  let : Nonempty (Partial D A) := ⟨target⟩
  refine ⟨liftReset outcome reset,
    independentOutcome_positive retargeted outcome q qtotal retainedPositive qpos, law, ?_, ?_⟩
  · intro z' d' a' b
    have mass := reset_marginal_of_readout retargeted acyclic read observedRegion ancestral
      readLocal outcome outside q qtotal base z' d' a' b
    have matched (row : Values D) : read row = (z', d', a') ∧ row outcome = b ↔
        coordinateRecord Z row = z' ∧ coordinateRecord B row = d' ∧
          coordinateRecord A row = a' ∧ row outcome = b := by
      simp only [read, Prod.mk.injEq, and_assoc]
    unfold Smoothing.eventMass
    calc
      _ = ∑ row, if read row = (z', d', a') ∧ row outcome = b then reset.joint Finset.univ row else 0 := by
        apply Finset.sum_congr rfl
        intro row _
        by_cases h : read row = (z', d', a') ∧ row outcome = b
        · simp [h, (matched row).mp h, liftReset, FiniteKernels.joint]
        · simp [h, show ¬ (coordinateRecord Z row = z' ∧ coordinateRecord B row = d' ∧
              coordinateRecord A row = a' ∧ row outcome = b) from fun hp => h ((matched row).mpr hp)]
      _ = _ := by
        change _ = treatmentCovariateMass retargeted read z' d' a' * q b
        convert mass using 1
        apply Finset.sum_congr rfl
        intro row _
        by_cases h : read row = (z', d', a') ∧ row outcome = b <;> simp [h, reset]
  · exact law.strict_propensity_defeat_independent_outcome coeff q y qtotal
      (outcomeVar_positive q y qpos nonconstant) z d target nonzero
      (law.propensity_diff_of_determinant z d target det)

end NPAdjustment.JointPropensity

#print axioms NPAdjustment.JointPropensity.actual_strict_defeat_of_recorded_determinant
