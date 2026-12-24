import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ParentRecording
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RelabelProductLaw
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RealWeights
import Mathlib.Tactic.FieldSimp

/-! Independent optional resets change only the stored parent tuples.
This exposes the positive recording channel in the whole same-graph SCM. -/

namespace CtfLean.ParentRecording

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization FiniteEventSums
open FiniteProductLaw RelabelProductLaw
open scoped BigOperators

universe u v w s t l
variable {V : Type u} {Value : V → Type v} {Recorded : V → Type w} {graph : Graph V}
variable {State : Type s} {OtherState : Type t}
variable (shape : ∀ x, Recorded x ≃ Value x × ParentValues Recorded graph x)

abbrev ResetNoise (Recorded : V → Type w) (graph : Graph V) :=
  (x : V) → Option (ParentValues Recorded graph x)

def resetModel (model : Model Value State graph) :
    Model Recorded (State × ResetNoise Recorded graph) graph where
  mechanism x state parents :=
    recordValue shape x (model.mechanism x state.1 (fun p edge => project shape p (parents p edge)))
      ((state.2 x).getD parents)

def resetLocalModel (model : LocalModel.{u,v,s,l} Value State graph) :
    LocalModel.{u,w,max s u w,max l u w} Recorded (State × ResetNoise Recorded graph) graph where
  Local x := model.Local x × Option (ParentValues Recorded graph x)
  project x state := (model.project x state.1, state.2 x)
  mechanism x localState parents :=
    recordValue shape x (model.mechanism x localState.1 (fun p edge => project shape p (parents p edge)))
      (localState.2.getD parents)

@[simp] theorem resetLocalModel_toModel (model : LocalModel.{u,v,s,l} Value State graph) :
    (resetLocalModel shape model).toModel = resetModel shape model.toModel :=
  rfl

theorem noReset_responseState (model : Model Value State graph) (state : State) :
    responseState (resetModel shape model) (state, fun _ => none) =
      responseState (recordedModel shape model) state :=
  rfl

def noiseAccepts (retained : V → Prop) (row : Valuation Recorded)
    (noise : ResetNoise Recorded graph) : Prop :=
  ∀ x, retained x → (noise x).getD (fun p _ => row p) = (shape x (row x)).2

theorem reset_kernel_event_iff (model : Model Value State graph) (state : State)
    (noise : ResetNoise Recorded graph) (retained : V → Prop) [DecidablePred retained]
    (row : Valuation Recorded) :
    (∀ x, retained x →
      runHard (resetModel shape model) (state, noise) (clampOutside retained row) x = row x) ↔
    (∀ x, retained x →
      runHard model state (clampOutside retained (projectRow shape row)) x = projectRow shape row x) ∧
      noiseAccepts shape retained row noise := by
  rw [kernel_event_iff_parent_constraints (resetModel shape model) (state, noise) retained row,
    kernel_event_iff_parent_constraints model state retained (projectRow shape row)]
  constructor
  · intro full
    have pairEq (x : V) (hx : retained x) :
        ((model.mechanism x state (fun p _ => projectRow shape row p)),
            (noise x).getD (fun p _ => row p)) = shape x (row x) := by
      have same := congrArg (shape x) (full x hx)
      simpa only [resetModel, recordValue, Equiv.apply_symm_apply, projectRow] using same
    exact ⟨fun x hx => congrArg Prod.fst (pairEq x hx), fun x hx => congrArg Prod.snd (pairEq x hx)⟩
  · rintro ⟨base, records⟩ x hx
    apply (shape x).injective
    simp only [resetModel, recordValue, Equiv.apply_symm_apply]
    exact Prod.ext (base x hx) (records x hx)

theorem reset_kernelMass_factor (model : Model Value State graph) (law : FiniteLaw State ℝ)
    (noise : FiniteLaw (ResetNoise Recorded graph) ℝ) (retained : V → Prop) (row : Valuation Recorded) :
    kernelMass (resetModel shape model) (product law noise) retained row =
      kernelMass model law retained (projectRow shape row) * mass noise (noiseAccepts shape retained row) := by
  classical
  change mass (product law noise) (fun state => ∀ x, retained x →
      runHard (resetModel shape model) state (clampOutside retained row) x = row x) =
    mass law (fun state => ∀ x, retained x →
      runHard model state (clampOutside retained (projectRow shape row)) x = projectRow shape row x) * _
  rw [← mass_rectangle]
  apply congrArg (mass (product law noise))
  funext sample
  exact propext (reset_kernel_event_iff shape model sample.1 sample.2 retained row)

section FiniteNoise

variable [∀ x, Fintype (ParentValues Recorded graph x)]

noncomputable def resetWeight (epsilon : ℝ) (x : V) :
    Option (ParentValues Recorded graph x) → ℝ
  | none => 1 - epsilon
  | some _ => epsilon / Fintype.card (ParentValues Recorded graph x)

theorem resetWeight_nonnegative (epsilon : ℝ) (low : 0 ≤ epsilon) (high : epsilon ≤ 1)
    (x : V) (noise : Option (ParentValues Recorded graph x)) :
    0 ≤ resetWeight epsilon x noise := by
  cases noise with
  | none => exact sub_nonneg.mpr high
  | some _ => exact div_nonneg low (Nat.cast_nonneg _)

private theorem parents_card_positive (reference : Valuation Recorded) (x : V) :
    0 < (Fintype.card (ParentValues Recorded graph x) : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun p _ => reference p⟩)

theorem resetWeight_normalized (reference : Valuation Recorded) (epsilon : ℝ) (x : V) :
    ∑ noise : Option (ParentValues Recorded graph x), resetWeight epsilon x noise = 1 := by
  have hcard := parents_card_positive (graph := graph) reference x
  have cancels : (Fintype.card (ParentValues Recorded graph x) : ℝ) *
      (epsilon / Fintype.card (ParentValues Recorded graph x)) = epsilon := by
    field_simp [hcard.ne']
  rw [Fintype.sum_option]
  simp only [resetWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cancels, sub_add_cancel]

variable [Fintype V] [DecidableEq V]

noncomputable def resetLaw (reference : Valuation Recorded) (epsilon : ℝ) (low : 0 ≤ epsilon)
    (high : epsilon ≤ 1) : FiniteLaw (ResetNoise Recorded graph) ℝ :=
  ofProduct (resetWeight epsilon) (resetWeight_nonnegative epsilon low high)
    (resetWeight_normalized reference epsilon)

theorem reset_compatible (reference : Valuation Recorded) (epsilon : ℝ) (low : 0 ≤ epsilon)
    (high : epsilon ≤ 1) (model : LocalModel.{u,v,s,l} Value State graph)
    (law : FiniteLaw State ℝ) (bidirected : V → V → Prop)
    (compatible : TermDAGEvaluation.Compatible model law bidirected) :
    TermDAGEvaluation.Compatible (resetLocalModel shape model)
      (product law (resetLaw reference epsilon low high)) bidirected := by
  classical
  intro left right separated
  let noise := resetLaw (graph := graph) reference epsilon low high
  have independentNoise : Independent (mass noise) (restrictBlock left) (restrictBlock right) := by
    rw [show noise = resetLaw reference epsilon low high from rfl, resetLaw, ofProduct_mass]
    exact product_independent_blocks (resetWeight epsilon) (resetWeight_normalized reference epsilon)
      left right separated.1
  have pairs := independent_pairs law noise (model.stateBlock left) (model.stateBlock right)
    (restrictBlock left) (restrictBlock right) (compatible left right separated) independentNoise
  let assemble (block : V → Prop) (coordinates :
      ((x : Subtype block) → model.Local x.val) ×
      ((x : Subtype block) → Option (ParentValues Recorded graph x.val))) :
      (x : Subtype block) → (resetLocalModel shape model).Local x.val :=
    fun x => (coordinates.1 x, coordinates.2 x)
  exact pairs.map (assemble left) (assemble right)

theorem positive_noiseAccepts (reference : Valuation Recorded) (epsilon : ℝ) (low : 0 < epsilon)
    (high : epsilon ≤ 1) (retained : V → Prop) (row : Valuation Recorded) :
    0 < mass (resetLaw reference epsilon low.le high) (noiseAccepts shape retained row) := by
  rw [resetLaw, ofProduct_mass]
  let target : ResetNoise Recorded graph := fun x => some (shape x (row x)).2
  apply finiteMass_pos_of_point _
    (fun point => Finset.prod_nonneg (fun x _ => resetWeight_nonnegative epsilon low.le high x (point x))) _ target
  · intro x _
    rfl
  · exact Finset.prod_pos (fun x _ => div_pos low (parents_card_positive reference x))

omit [Fintype V] [DecidableEq V] [∀ x, Fintype (ParentValues Recorded graph x)] in
private theorem observed_eq_fullKernel {D : V → Type*} {E : Type*} (model : Model D E graph)
    (law : FiniteLaw E ℝ) (row : Valuation D) :
    observedMass model law row = kernelMass model law (fun _ => True) row := by
  classical
  unfold observedMass kernelMass
  apply @eventMass_eq_of_equivalence
  intro state
  have clamp (decideFull : DecidablePred (fun _ : V => True)) :
      @clampOutside V D (fun _ => True) decideFull row = fun _ => none := by
    funext x
    exact ite_eq_left trivial
  rw [clamp]
  exact ⟨fun h x _ => h x, fun h x => h x trivial⟩

theorem reset_observed_positive (reference : Valuation Recorded) (epsilon : ℝ)
    (low : 0 < epsilon) (high : epsilon ≤ 1) (model : Model Value State graph) (law : FiniteLaw State ℝ)
    (positive : ∀ row, 0 < observedMass model law row) (row : Valuation Recorded) :
    0 < observedMass (resetModel shape model) (product law (resetLaw reference epsilon low.le high)) row := by
  rw [observed_eq_fullKernel, reset_kernelMass_factor, ← observed_eq_fullKernel]
  exact mul_pos (positive _) (positive_noiseAccepts shape reference epsilon low high _ row)

theorem reset_supplied_agreement {Experiment : Type*} (reference : Valuation Recorded)
    (epsilon : ℝ) (low : 0 ≤ epsilon) (high : epsilon ≤ 1) (nodes : Experiment → List V)
    (first : Model Value State graph) (second : Model Value OtherState graph)
    (leftLaw : FiniteLaw State ℝ) (rightLaw : FiniteLaw OtherState ℝ)
    (same : ∀ experiment row, kernelMass first leftLaw (fun x => x ∈ nodes experiment) row =
      kernelMass second rightLaw (fun x => x ∈ nodes experiment) row) :
    ∀ experiment row,
      kernelMass (resetModel shape first) (product leftLaw (resetLaw reference epsilon low high))
        (fun x => x ∈ nodes experiment) row =
      kernelMass (resetModel shape second) (product rightLaw (resetLaw reference epsilon low high))
        (fun x => x ∈ nodes experiment) row := by
  intro experiment row
  rw [reset_kernelMass_factor, reset_kernelMass_factor, same]

end FiniteNoise

#print axioms reset_kernel_event_iff
#print axioms reset_kernelMass_factor
#print axioms reset_compatible
#print axioms reset_observed_positive
#print axioms reset_supplied_agreement

end CtfLean.ParentRecording
