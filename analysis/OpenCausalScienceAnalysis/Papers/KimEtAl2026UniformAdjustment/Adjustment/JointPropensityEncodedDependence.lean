import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointPropensityAlphabets
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointPropensityLocalLaw
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointPropensitySmooth
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! The XOR circuit, encoded on prescribed treatment alphabets, gives an
actual positive finite DAG law with a nonzero observed determinant. -/

namespace NPAdjustment.JointPropensity.Circuit

open CtfLean.WorldTerms NPAdjustment.FullDagRouting
open SequentialAdjustment SequentialAdjustment.Coordinates
open NPAdjustment.JointPropensity.Codec NPAdjustment.JointPropensity.LocalLaw
open scoped BigOperators Classical

variable {V : Type} {g : Graph V} {D : V → Type} {start stop : V} {mark : Bool} {n : ℕ}
variable [Fintype V] [DecidableEq V] [∀ v, Fintype (D v)]

abbrev FiniteRecord (D : V → Type) (s : Finset V) := (v : s) → D v.val

def record (s : Finset V) (row : Values D) : FiniteRecord D s := fun v => row v.val

private noncomputable def fair (_ : V) (_ : Bool) : ℝ := 1 / 2

omit [Fintype V] [DecidableEq V] in
private theorem fair_total (v : V) : ∑ b, fair v b = 1 := by
  rw [Fintype.sum_bool]
  norm_num [fair]

private noncomputable def trajectoryEvent (mechanism : LocalStep g D (fun _ => Bool))
    (event : Values D → Prop) : ℝ :=
  ∑ noise : V → Bool, if event (observational mechanism noise) then ∏ v, fair v (noise v) else 0

omit [∀ v, Fintype (D v)] in
private theorem trajectory_pos (mechanism : LocalStep g D (fun _ => Bool))
    (event : Values D → Prop) (noise : V → Bool) (hit : event (observational mechanism noise)) :
    0 < trajectoryEvent mechanism event := by
  have pos (u : V → Bool) : 0 < ∏ v, fair v (u v) :=
    Finset.prod_pos fun v _ => by norm_num [fair]
  unfold trajectoryEvent
  exact Finset.sum_pos' (fun u _ => by split_ifs <;> first | exact (pos u).le | exact le_rfl)
    ⟨noise, Finset.mem_univ noise, by simpa only [hit, ite_true] using pos noise⟩

omit [Fintype V] [DecidableEq V] in
private theorem kernel_nonnegative (mechanism : LocalStep g D (fun _ => Bool)) :
    ∀ v row b, 0 ≤ (kernelsOfNoise mechanism fair fair_total).probability v row b := by
  intro v row b
  change 0 ≤ ∑ u : Bool, if mechanism v u (fun p _ => row p) = b then fair v u else 0
  apply Finset.sum_nonneg
  intro noise _
  split_ifs <;> norm_num [fair]

/-- The full joint treatment vector has a cell conditionally associated with
an added covariate record. Each treatment vertex keeps its prescribed
finite alphabet, and the returned DAG kernels are all strictly positive. -/
theorem Numbered.positive_recorded_dependence
    (A Z B : Finset V)
    (w : Numbered (cutGraph g (fun v => v ∈ A) start mark) (fun v => v ∈ Z) start stop n)
    (disjointAZ : ∀ v, v ∈ A → v ∉ Z) (hs : start ∈ A) (ht : stop ∈ B)
    (stopExternal : stop ∉ A) (stopUnconditioned : stop ∉ Z)
    (nonTreatment : ∀ v, v ∉ A → block (Fin (n + 1)) (Fin n) ≃ D v)
    (treatment : ∀ v, v ∈ A → Bool ↪ D v) :
    ∃ K : FiniteKernels g.parent D, (∀ v row b, 0 < K.probability v row b) ∧
      ∃ z : FiniteRecord D Z, ∃ d : FiniteRecord D B, ∃ a : FiniteRecord D A,
        Smoothing.eventMass K (fun row => record Z row = z ∧ record B row = d ∧ record A row = a) *
          Smoothing.eventMass K (fun row => record Z row = z) ≠
        Smoothing.eventMass K (fun row => record Z row = z ∧ record B row = d) *
          Smoothing.eventMass K (fun row => record Z row = z ∧ record A row = a) := by
  let mechanism := prescribedStep w nonTreatment treatment
  let zero := observational mechanism (fun _ => false)
  let one := observational mechanism (fun _ => true)
  let z := record Z zero
  let d := record B one
  let a := record A zero
  let K := kernelsOfNoise mechanism fair fair_total
  have readMass (event : Values D → Prop) : trajectoryEvent mechanism event =
      Smoothing.eventMass K event := event_mass_eq_kernel_joint mechanism fair fair_total event
  have Aevent : 0 < trajectoryEvent mechanism (fun row => record Z row = z ∧ record A row = a) :=
    trajectory_pos mechanism _ (fun _ => false) ⟨rfl, rfl⟩
  have sameZ : record Z one = z := by
    funext v
    have vOutside : v.val ∉ A := fun h => (disjointAZ v.val h) v.property
    change one v.val = zero v.val
    rw [show one v.val = _ from prescribed_at_nontreatment w disjointAZ nonTreatment treatment _ vOutside,
      show zero v.val = _ from prescribed_at_nontreatment w disjointAZ nonTreatment treatment _ vOutside,
      w.constant_noises_same_record v.val v.property]
  have Devent : 0 < trajectoryEvent mechanism (fun row => record Z row = z ∧ record B row = d) :=
    trajectory_pos mechanism _ (fun _ => true) ⟨sameZ, rfl⟩
  have empty : trajectoryEvent mechanism
      (fun row => record Z row = z ∧ record B row = d ∧ record A row = a) = 0 := by
    have impossible (noise : V → Bool) : ¬ (record Z (observational mechanism noise) = z ∧
        record B (observational mechanism noise) = d ∧ record A (observational mechanism noise) = a) := by
      intro ⟨givenZ, givenD, givenA⟩
      have zeroReports (r : Fin n) : (factual w.layout (fun u _ => noise u) (w.readAt r)).2 r = false := by
        let v := w.readAt r
        have selected : v ∈ Z := w.selected r
        have outside : v ∉ A := fun h => (disjointAZ v h) selected
        have h := congrArg (fun p : FiniteRecord D Z => p ⟨v, selected⟩) givenZ
        change observational mechanism noise v = zero v at h
        rw [show observational mechanism noise v = _ from
          prescribed_at_nontreatment w disjointAZ nonTreatment treatment noise outside,
          show zero v = _ from prescribed_at_nontreatment w disjointAZ nonTreatment treatment _ outside] at h
        have raw := congrArg (fun p : block (Fin (n + 1)) (Fin n) => p.2 r)
          ((nonTreatment v outside).injective h)
        exact raw.trans ((factual_correct w.layout (fun _ _ => false) v).2 r (w.outGate r))
      have firstBit : (factual w.layout (fun u _ => noise u) start).1 0 = false := by
        have h := congrArg (fun p : FiniteRecord D A => p ⟨start, hs⟩) givenA
        change observational mechanism noise start = zero start at h
        rw [show observational mechanism noise start = _ from
          prescribed_at_treatment w disjointAZ nonTreatment treatment noise hs,
          show zero start = _ from prescribed_at_treatment w disjointAZ nonTreatment treatment _ hs] at h
        exact ((treatment start hs).injective h).trans
          ((factual_correct w.layout (fun _ _ => false) start).1 0 w.starts (disjointAZ _ hs))
      have lastBit : (factual w.layout (fun u _ => noise u) stop).1 (Fin.last n) = true := by
        have h := congrArg (fun p : FiniteRecord D B => p ⟨stop, ht⟩) givenD
        change observational mechanism noise stop = one stop at h
        rw [show observational mechanism noise stop = _ from
          prescribed_at_nontreatment w disjointAZ nonTreatment treatment noise stopExternal,
          show one stop = _ from prescribed_at_nontreatment w disjointAZ nonTreatment treatment _ stopExternal] at h
        have raw := congrArg (fun p : block (Fin (n + 1)) (Fin n) => p.1 (Fin.last n))
          ((nonTreatment stop stopExternal).injective h)
        exact raw.trans ((factual_correct w.layout (fun _ _ => true) stop).1 (Fin.last n)
          w.ends stopUnconditioned)
      have equal := w.zero_reports_endpoints (disjointAZ _ hs) stopUnconditioned
        (fun u _ => noise u) zeroReports
      rw [firstBit, lastBit] at equal
      exact Bool.noConfusion equal
    simp [trajectoryEvent, impossible]
  rw [readMass] at Aevent Devent empty
  have determinant : Smoothing.eventMass K
      (fun row => record Z row = z ∧ record B row = d ∧ record A row = a) *
        Smoothing.eventMass K (fun row => record Z row = z) ≠
        Smoothing.eventMass K (fun row => record Z row = z ∧ record B row = d) *
        Smoothing.eventMass K (fun row => record Z row = z ∧ record A row = a) := by
    rw [empty, zero_mul]
    exact ne_of_lt (mul_pos Devent Aevent)
  have cardPos (v : V) : (0 : ℝ) < Fintype.card (D v) := by
    by_cases h : v ∈ A
    · exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨treatment v h false⟩)
    · exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨nonTreatment v h (fun _ => false, fun _ => false)⟩)
  let uniform : ∀ v, D v → ℝ := fun v _ => (Fintype.card (D v) : ℝ)⁻¹
  have total (v : V) : ∑ b, uniform v b = 1 := by
    simp [uniform, nsmul_eq_mul, ne_of_gt (cardPos v)]
  have positive (v : V) (b : D v) : 0 < uniform v b := inv_pos.mpr (cardPos v)
  obtain ⟨K', positive', witness⟩ := Smoothing.positive_model_with_determinant K
    (kernel_nonnegative mechanism) uniform total positive _ _ _ _ determinant
  exact ⟨K', positive', z, d, a, witness⟩

end NPAdjustment.JointPropensity.Circuit

#print axioms NPAdjustment.JointPropensity.Circuit.Numbered.positive_recorded_dependence
