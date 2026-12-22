import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointPropensityRelabel
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointPropensitySmooth

/-! Move an observed dependence determinant to any prescribed joint action
by coordinatewise changes of treatment labels inside the same DAG model. -/

namespace NPAdjustment.JointPropensity.Relabel

open SequentialAdjustment SequentialAdjustment.Coordinates SequentialAdjustment.Graphical
open scoped BigOperators Classical

variable {V : Type*} {D : V → Type*} {G : Arrow V}
variable [Fintype V] [DecidableEq V] [∀ v, Fintype (D v)]

def coordinateRecord (s : Finset V) (row : Values D) : Partial D s := fun v => row v.val

private noncomputable def swapAt (s : Finset V) (source target : Partial D s) (v : V) : D v ≃ D v :=
  if h : v ∈ s then Equiv.swap (source ⟨v, h⟩) (target ⟨v, h⟩) else Equiv.refl _

private theorem event_of_image (K : FiniteKernels G D) (e : ∀ v, D v ≃ D v)
    (old new : Values D → Prop)
    (correct : ∀ row, new ((Equiv.piCongrRight e) row) ↔ old row) :
    Smoothing.eventMass (relabel K e) new = Smoothing.eventMass K old := by
  have h : new = fun row => old ((Equiv.piCongrRight e).symm row) := by
    funext row
    apply propext
    simpa using correct ((Equiv.piCongrRight e).symm row)
  rw [h]
  exact relabel_event_mass K e old

/-- The target is arbitrary in the whole action product. Covariate records
are unchanged since neither covariate block contains treatment vertices. -/
theorem retarget_recorded_determinant (K : FiniteKernels G D)
    (positive : ∀ v row b, 0 < K.probability v row b)
    (A Z B : Finset V) (AZ : Disjoint A Z) (AB : Disjoint A B)
    (z : Partial D Z) (d : Partial D B) (a target : Partial D A)
    (difference : Smoothing.eventMass K
      (fun row => coordinateRecord Z row = z ∧ coordinateRecord B row = d ∧ coordinateRecord A row = a) *
        Smoothing.eventMass K (fun row => coordinateRecord Z row = z) ≠
      Smoothing.eventMass K (fun row => coordinateRecord Z row = z ∧ coordinateRecord B row = d) *
        Smoothing.eventMass K (fun row => coordinateRecord Z row = z ∧ coordinateRecord A row = a)) :
    ∃ K' : FiniteKernels G D, (∀ v row b, 0 < K'.probability v row b) ∧
      Smoothing.eventMass K'
        (fun row => coordinateRecord Z row = z ∧ coordinateRecord B row = d ∧ coordinateRecord A row = target) *
          Smoothing.eventMass K' (fun row => coordinateRecord Z row = z) ≠
        Smoothing.eventMass K' (fun row => coordinateRecord Z row = z ∧ coordinateRecord B row = d) *
          Smoothing.eventMass K' (fun row => coordinateRecord Z row = z ∧ coordinateRecord A row = target) := by
  let e := swapAt A a target
  let shift := Equiv.piCongrRight e
  let K' := relabel K e
  have fixed (S : Finset V) (disjoint : Disjoint A S) (row : Values D) :
      coordinateRecord S (shift row) = coordinateRecord S row := by
    funext v
    have noA : v.val ∉ A := fun h => Finset.disjoint_left.mp disjoint h v.property
    change e v.val (row v.val) = _
    simp [e, swapAt, noA, coordinateRecord]
  have retarget (row : Values D) : coordinateRecord A (shift row) = target ↔ coordinateRecord A row = a := by
    constructor
    · intro h
      funext v
      have atV := congrFun h v
      change e v.val (row v.val) = target v at atV
      have map : e v.val (a v) = target v := by
        unfold e swapAt
        rw [dite_eq_left v.property]
        exact Equiv.swap_apply_left _ _
      exact (e v.val).injective (atV.trans map.symm)
    · intro h
      funext v
      have atV := congrFun h v
      change e v.val (row v.val) = target v
      change row v.val = a v at atV
      rw [atV]
      unfold e swapAt
      rw [dite_eq_left v.property]
      exact Equiv.swap_apply_left _ _
  have joint : Smoothing.eventMass K'
        (fun row => coordinateRecord Z row = z ∧ coordinateRecord B row = d ∧ coordinateRecord A row = target) =
      Smoothing.eventMass K
        (fun row => coordinateRecord Z row = z ∧ coordinateRecord B row = d ∧ coordinateRecord A row = a) :=
    event_of_image K e _ _ (fun row => by rw [fixed Z AZ row, fixed B AB row, retarget])
  have cond : Smoothing.eventMass K' (fun row => coordinateRecord Z row = z) =
      Smoothing.eventMass K (fun row => coordinateRecord Z row = z) :=
    event_of_image K e _ _ (fun row => by rw [fixed Z AZ row])
  have extra : Smoothing.eventMass K' (fun row => coordinateRecord Z row = z ∧ coordinateRecord B row = d) =
      Smoothing.eventMass K (fun row => coordinateRecord Z row = z ∧ coordinateRecord B row = d) :=
    event_of_image K e _ _ (fun row => by rw [fixed Z AZ row, fixed B AB row])
  have action : Smoothing.eventMass K' (fun row => coordinateRecord Z row = z ∧ coordinateRecord A row = target) =
      Smoothing.eventMass K (fun row => coordinateRecord Z row = z ∧ coordinateRecord A row = a) :=
    event_of_image K e _ _ (fun row => by rw [fixed Z AZ row, retarget])
  refine ⟨K', relabel_positive K e positive, ?_⟩
  rw [joint, cond, extra, action]
  exact difference

end NPAdjustment.JointPropensity.Relabel

#print axioms NPAdjustment.JointPropensity.Relabel.retarget_recorded_determinant
