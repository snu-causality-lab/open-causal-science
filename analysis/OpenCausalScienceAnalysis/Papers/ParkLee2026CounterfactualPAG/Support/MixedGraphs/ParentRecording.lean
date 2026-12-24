import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TermDAGEvaluation
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteEventSums
import Mathlib.Logic.Equiv.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Record a mechanism's entire parent tuple in its output. Deterministic
records can be nonpositive, but preserve graph compatibility and all
agreements between supplied kernels, even on the new intervention rows. -/

namespace CtfLean.ParentRecording

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization FiniteEventSums
open scoped BigOperators

universe u v w s t l
variable {V : Type u} {Value : V → Type v} {Recorded : V → Type w} {graph : Graph V}
variable {State : Type s} {OtherState : Type t}
variable (shape : ∀ x, Recorded x ≃ Value x × ParentValues Recorded graph x)

def project (x : V) (value : Recorded x) : Value x := (shape x value).1

def recordValue (x : V) (value : Value x) (parents : ParentValues Recorded graph x) : Recorded x :=
  (shape x).symm (value, parents)

@[simp] theorem project_recordValue (x : V) (value : Value x)
    (parents : ParentValues Recorded graph x) : project shape x (recordValue shape x value parents) = value := by
  simp [project, recordValue]

@[simp] theorem parents_recordValue (x : V) (value : Value x) (parents : ParentValues Recorded graph x) :
    (shape x (recordValue shape x value parents)).2 = parents := by
  simp [recordValue]

def projectRow (row : Valuation Recorded) : Valuation Value :=
  fun x => project shape x (row x)

def recordedModel (model : Model Value State graph) : Model Recorded State graph where
  mechanism x state parents :=
    recordValue shape x (model.mechanism x state (fun p edge => project shape p (parents p edge))) parents

def recordedLocalModel (model : LocalModel.{u,v,s,l} Value State graph) :
    LocalModel.{u,w,s,l} Recorded State graph where
  Local := model.Local
  project := model.project
  mechanism x localState parents :=
    recordValue shape x (model.mechanism x localState (fun p edge => project shape p (parents p edge))) parents

@[simp] theorem recordedLocalModel_toModel (model : LocalModel.{u,v,s,l} Value State graph) :
    (recordedLocalModel shape model).toModel = recordedModel shape model.toModel :=
  rfl

theorem recorded_compatible (model : LocalModel.{u,v,s,l} Value State graph) (law : FiniteLaw State ℝ)
    (bidirected : V → V → Prop) (compatible : TermDAGEvaluation.Compatible model law bidirected) :
    TermDAGEvaluation.Compatible (recordedLocalModel shape model) law bidirected :=
  compatible

def projectHard (hard : HardIntervention Recorded) : HardIntervention Value :=
  fun x => (hard x).map (project shape x)

/-- Projecting a recorded response gives the old response under the
projected intervention, including arbitrary new intervention values. -/
theorem project_runHard_recorded (model : Model Value State graph) (state : State)
    (hard : HardIntervention Recorded) (x : V) :
    project shape x (runHard (recordedModel shape model) state hard x) =
      runHard model state (projectHard shape hard) x := by
  refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction
    (C := fun x => project shape x (runHard (recordedModel shape model) state hard x) =
      runHard model state (projectHard shape hard) x) x ?_
  intro x ih
  rw [runHard.eq_def (recordedModel shape model) state hard x,
    runHard.eq_def model state (projectHard shape hard) x]
  cases fixed : hard x with
  | some value => simp only [projectHard, fixed, Option.map_some]
  | none =>
    simp only [projectHard, fixed, Option.map_none, recordedModel, project_recordValue]
    apply congrArg (model.mechanism x state)
    funext p edge
    exact ih p (graph.parentBefore edge)

/-- A recorded mechanism equation is exactly the old mechanism equation
together with equality of the entire displayed parent tuple. -/
theorem recorded_mechanism_eq_iff (model : Model Value State graph) (state : State)
    (x : V) (input : ParentValues Recorded graph x) (output : Recorded x) :
    (recordedModel shape model).mechanism x state input = output ↔
      model.mechanism x state (fun p edge => project shape p (input p edge)) =
        project shape x output ∧ (shape x output).2 = input := by
  constructor
  · intro equal
    have pairs := congrArg (shape x) equal
    change shape x (recordValue shape x _ input) = shape x output at pairs
    constructor
    · simpa only [recordValue, Equiv.apply_symm_apply, project] using congrArg Prod.fst pairs
    · simpa only [recordValue, Equiv.apply_symm_apply] using (congrArg Prod.snd pairs).symm
  · rintro ⟨valueEqual, tupleEqual⟩
    apply (shape x).injective
    change shape x (recordValue shape x _ input) = shape x output
    simp only [recordValue, Equiv.apply_symm_apply]
    exact Prod.ext valueEqual tupleEqual.symm

/-- The deterministic records constrain only the retained outcomes, not the
clamped intervention cells. -/
def recordsMatch (retained : V → Prop) (row : Valuation Recorded) : Prop :=
  ∀ x, retained x → (shape x (row x)).2 = (fun p _ => row p)

noncomputable def recordIndicator (retained : V → Prop) (row : Valuation Recorded) : ℝ := by
  classical
  exact if recordsMatch shape retained row then 1 else 0

theorem recorded_kernel_event_iff (model : Model Value State graph) (state : State)
    (retained : V → Prop) [DecidablePred retained] (row : Valuation Recorded) :
    (∀ x, retained x →
      runHard (recordedModel shape model) state (clampOutside retained row) x = row x) ↔
      (∀ x, retained x →
        runHard model state (clampOutside retained (projectRow shape row)) x = projectRow shape row x) ∧
      recordsMatch shape retained row := by
  rw [kernel_event_iff_parent_constraints (recordedModel shape model) state retained row,
    kernel_event_iff_parent_constraints model state retained (projectRow shape row)]
  constructor
  · intro holds
    exact ⟨fun x hx => ((recorded_mechanism_eq_iff shape model state x _ _).mp (holds x hx)).1,
      fun x hx => ((recorded_mechanism_eq_iff shape model state x _ _).mp (holds x hx)).2⟩
  · rintro ⟨base, records⟩ x hx
    exact (recorded_mechanism_eq_iff shape model state x _ _).mpr ⟨base x hx, records x hx⟩

/-- The ordinary kernel is the old kernel times the indicator that each
retained displayed record matches its enlarged parent row. -/
theorem kernelMass_recorded (model : Model Value State graph) (law : FiniteLaw State ℝ)
    (retained : V → Prop) (row : Valuation Recorded) :
    kernelMass (recordedModel shape model) law retained row =
      kernelMass model law retained (projectRow shape row) * recordIndicator shape retained row := by
  classical
  by_cases matched : recordsMatch shape retained row
  · rw [recordIndicator, ite_eq_left matched, mul_one]
    unfold kernelMass
    apply @eventMass_eq_of_equivalence
    intro state
    exact (recorded_kernel_event_iff shape model state retained row).trans (and_iff_left matched)
  · rw [recordIndicator, ite_eq_right matched, mul_zero]
    change mass law (fun state => ∀ x, retained x →
      runHard (recordedModel shape model) state (clampOutside retained row) x = row x) = 0
    have empty : (fun state => ∀ x, retained x →
        runHard (recordedModel shape model) state (clampOutside retained row) x = row x) =
        (fun _ => False) :=
      funext fun state => propext ⟨fun holds =>
        matched ((recorded_kernel_event_iff shape model state retained row).mp holds).2, False.elim⟩
    rw [empty, mass_false]

noncomputable def recordEntryIndicator (row : Valuation Recorded) (x : V) : ℝ := by
  classical
  exact if (shape x (row x)).2 = (fun p _ => row p) then 1 else 0

theorem recordIndicator_eq_product (retained : Finset V) (row : Valuation Recorded) :
    recordIndicator shape (fun x => x ∈ retained) row = ∏ x ∈ retained, recordEntryIndicator shape row x := by
  classical
  by_cases matched : recordsMatch shape (fun x => x ∈ retained) row
  · rw [recordIndicator, ite_eq_left matched]
    symm
    apply Finset.prod_eq_one
    intro x member
    exact ite_eq_left (matched x member)
  · rw [recordIndicator, ite_eq_right matched]
    have mismatch : ∃ x ∈ retained, (shape x (row x)).2 ≠ (fun p _ => row p) := by
      by_contra absent
      apply matched
      intro x member
      exact Classical.byContradiction fun wrong => absent ⟨x, member, wrong⟩
    obtain ⟨x, member, different⟩ := mismatch
    symm
    apply Finset.prod_eq_zero member
    exact ite_eq_right different

theorem kernelMass_recorded_finset (model : Model Value State graph) (law : FiniteLaw State ℝ)
    (retained : Finset V) (row : Valuation Recorded) :
    kernelMass (recordedModel shape model) law (fun v => v ∈ retained) row =
      kernelMass model law (fun v => v ∈ retained) (projectRow shape row) *
        ∏ x ∈ retained, recordEntryIndicator shape row x := by
  rw [kernelMass_recorded, recordIndicator_eq_product]

/-- Two recorded models supplied with the same experimental kernels still
agree at every full enlarged row. -/
theorem supplied_kernel_agreement_recorded {Experiment : Type*} (nodes : Experiment → List V)
    (first : Model Value State graph) (second : Model Value OtherState graph)
    (leftLaw : FiniteLaw State ℝ) (rightLaw : FiniteLaw OtherState ℝ)
    (same : ∀ experiment row, kernelMass first leftLaw (fun x => x ∈ nodes experiment) row =
      kernelMass second rightLaw (fun x => x ∈ nodes experiment) row) :
    ∀ experiment row, kernelMass (recordedModel shape first) leftLaw
        (fun x => x ∈ nodes experiment) row =
      kernelMass (recordedModel shape second) rightLaw (fun x => x ∈ nodes experiment) row := by
  intro experiment row
  rw [kernelMass_recorded, kernelMass_recorded, same]

#print axioms recorded_compatible
#print axioms project_runHard_recorded
#print axioms recorded_kernel_event_iff
#print axioms kernelMass_recorded
#print axioms kernelMass_recorded_finset
#print axioms supplied_kernel_agreement_recorded

end CtfLean.ParentRecording
