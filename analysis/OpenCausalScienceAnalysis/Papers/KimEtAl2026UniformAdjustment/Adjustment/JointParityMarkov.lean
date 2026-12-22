import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointParityRouting
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointParityProductMeasure
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointKernelMarkov

/-! Full-DAG routed finite mechanisms induce the parent-kernel law for
the very measure on which the witness variance is computed. -/

namespace NPAdjustment.JointParity

open MeasureTheory ProbabilityTheory OpenCausalScience Adjustment.GlobalMarkov
open CtfLean.WorldTerms NPAdjustment.FullDagRouting NPAdjustment.GlobalMarkovLink
open NPAdjustment.JointFiniteMeasure NPAdjustment.JointKernelMarkov
open scoped BigOperators

variable {n : ℕ} {Root : Type} {g : Graph (Fin n)} {vis : Fin n → Prop}
variable {Value Noise : Fin n → Type} {RootValue : Root → Type}
variable {d : Routes g vis Root}

abbrev RoutedState (d : Routes g vis Root) (Noise : Fin n → Type) (RootValue : Root → Type) :=
  (v : Fin n) → FullNoise d Noise RootValue v

noncomputable def routedDag (g : Graph (Fin n)) : DAG n :=
  toDAG g.parent g.rank g.parentBefore

noncomputable def routedObservations (m : Canonical d Value Noise RootValue)
    (v : Fin n) (state : RoutedState d Noise RootValue) : FullValue d Value RootValue v :=
  runHard (fullModel m) state (fun _ => none) v

noncomputable def routedMechanism (m : Canonical d Value Noise RootValue) (v : Fin n)
    (input : Coords (FullValue d Value RootValue) (parentMask (routedDag g) v) ×
      FullNoise d Noise RootValue v) : FullValue d Value RootValue v :=
  fullMechanism m v input.2 (fun p arrow =>
    input.1 ⟨p, (toDAG_edge (e := g.parent) (r := g.rank) (ranked := fun {_ _} h => g.parentBefore h)).mpr arrow⟩)

theorem routed_equation (m : Canonical d Value Noise RootValue) (v : Fin n)
    (state : RoutedState d Noise RootValue) :
    routedObservations m v state = routedMechanism m v
      (fun p => routedObservations m p.val state, state v) := by
  unfold routedObservations
  rw [runHard.eq_def (fullModel m) state (fun _ => none) v]
  rfl

theorem routed_observed_read (m : Canonical d Value Noise RootValue)
    (state : RoutedState d Noise RootValue) (v : Obs vis) :
    observedOutput m state (fun _ => none) v =
      cast (fullValue_visible d v.val v.property) (routedObservations m v.val state) := by
  unfold observedOutput routedObservations
  have hard : fullHard (Value := Value) (RootValue := RootValue) d
      (fun _ : Obs vis => none) = fun _ => none := by
    funext j
    by_cases seen : vis j <;> simp [fullHard, seen]
  rw [hard]

variable [∀ i, MeasurableSpace (FullValue d Value RootValue i)]
variable [∀ i, MeasurableSpace (FullNoise d Noise RootValue i)]
variable [∀ i, MeasurableSingletonClass (FullNoise d Noise RootValue i)]
variable [∀ i, Fintype (FullNoise d Noise RootValue i)]
variable [∀ i, Nonempty (FullNoise d Noise RootValue i)]
variable [∀ i, Fintype (FullValue d Value RootValue i)]
variable [∀ i, MeasurableSingletonClass (FullValue d Value RootValue i)]

/-- Local mechanism evaluation with the product noise projections is the
structural equation model of the original DAG. -/
theorem routed_isDagSCM (m : Canonical d Value Noise RootValue)
    (mass : Mass (RoutedState d Noise RootValue))
    (weight : (i : Fin n) → FullNoise d Noise RootValue i → ℝ)
    (positive : ∀ i u, 0 < weight i u)
    (factor : ∀ state, mass.prob state = ∏ i, weight i (state i)) :
    IsDagSCM mass.measure (routedDag g) (routedObservations m)
      (fun i state => state i) (routedMechanism m) := by
  refine ⟨fun i => measurable_pi_apply i, independent_of_product_mass mass weight positive factor,
    fun i => measurable_of_countable _, ?_⟩
  exact routed_equation m

variable [∀ i, StandardBorelSpace (FullValue d Value RootValue i)]
variable [∀ i, Nonempty (FullValue d Value RootValue i)]
variable [∀ i, StandardBorelSpace (FullNoise d Noise RootValue i)]

/-- Apply the general factorization theorem to the finite routed witness
with its own variance measure. -/
theorem routed_parentKernelLaw (m : Canonical d Value Noise RootValue)
    (mass : Mass (RoutedState d Noise RootValue))
    (weight : (i : Fin n) → FullNoise d Noise RootValue i → ℝ)
    (positive : ∀ i u, 0 < weight i u)
    (factor : ∀ state, mass.prob state = ∏ i, weight i (state i)) :
    ParentKernelLaw mass.measure (routedDag g) (routedObservations m) :=
  of_structural_model (routed_isDagSCM m mass weight positive factor)

end NPAdjustment.JointParity

#print axioms NPAdjustment.JointParity.routed_observed_read
#print axioms NPAdjustment.JointParity.routed_isDagSCM
#print axioms NPAdjustment.JointParity.routed_parentKernelLaw
