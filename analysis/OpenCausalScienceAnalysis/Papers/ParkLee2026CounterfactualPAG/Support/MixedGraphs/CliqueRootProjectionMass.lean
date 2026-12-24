import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CliqueRootProjection
import Mathlib.Data.Fintype.Pi

/-! The added one-point roots preserve the actual model's supplied kernels
and counterfactual probabilities. -/

namespace CtfLean.CliqueRootRecording.Presentation

open WorldTerms FiniteExogenous FiniteProductLaw HiddenElimination
open KernelSemantics KernelFactorization TermRatioSemantics
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {Value : V → Type}
variable {graph : Graph V} {bidirected : V → V → Prop}
variable {model : PositiveModel Value graph bidirected}

@[instance_reducible]
noncomputable def edgeRootFinite : Fintype (EdgeRoot bidirected) := by
  classical
  infer_instance

@[instance_reducible]
noncomputable def paddedRootFinite (roots : Presentation model) :
    Fintype (roots.Root ⊕ EdgeRoot bidirected) :=
  letI := roots.rootFinite
  letI : Fintype (EdgeRoot bidirected) := edgeRootFinite
  inferInstance

@[instance_reducible]
def paddedRootDecidableEq (roots : Presentation model) :
    DecidableEq (roots.Root ⊕ EdgeRoot bidirected) :=
  letI := roots.rootDecidableEq
  inferInstance

@[instance_reducible]
def paddedValueFinite (roots : Presentation model) (r : roots.Root ⊕ EdgeRoot bidirected) :
    Fintype (roots.PaddedRootValue r) :=
  match r with
  | .inl root => roots.rootValueFinite root
  | .inr _ => inferInstanceAs (Fintype Unit)

def paddedWeight (roots : Presentation model) :
    (r : roots.Root ⊕ EdgeRoot bidirected) → roots.PaddedRootValue r → ℝ
  | .inl root => roots.weight root
  | .inr _ => fun _ => 1

omit [Fintype V] [DecidableEq V] in
theorem paddedWeight_nonnegative (roots : Presentation model) :
    ∀ r a, 0 ≤ roots.paddedWeight r a := by
  intro r
  cases r with
  | inl root => exact roots.nonnegative root
  | inr _ => exact fun _ => zero_le_one

omit [Fintype V] [DecidableEq V] in
theorem paddedWeight_normalized (roots : Presentation model) :
    letI := roots.paddedValueFinite
    ∀ r, ∑ a, roots.paddedWeight r a = 1 := by
  intro r
  cases r with
  | inl root => exact roots.normalized root
  | inr edge =>
    change (∑ _ : Unit, (1 : ℝ)) = 1
    simp

noncomputable def paddedLaw (roots : Presentation model) :
    FiniteLaw ((r : roots.Root ⊕ EdgeRoot bidirected) → roots.PaddedRootValue r) ℝ :=
  letI := roots.paddedRootFinite
  letI := roots.paddedRootDecidableEq
  letI := roots.paddedValueFinite
  ofProduct roots.paddedWeight roots.paddedWeight_nonnegative roots.paddedWeight_normalized

/-- Every draw from the padded model has exactly the original law under
the original-state identification. The law remains a product on roots. -/
theorem padded_mass_pullback_eq (roots : Presentation model) (event : model.State → Prop) :
    mass roots.paddedLaw (fun state => event (roots.encode (roots.forgetPadding state))) =
      mass model.law event := by
  classical
  let _ := roots.rootFinite
  let _ := roots.rootDecidableEq
  let _ := roots.rootValueFinite
  let _ := roots.paddedRootFinite
  let _ := roots.paddedRootDecidableEq
  let _ := roots.paddedValueFinite
  let _ : Fintype (EdgeRoot bidirected) := edgeRootFinite
  rw [roots.mass_eq event, paddedLaw, ofProduct_mass, rootMass]
  unfold finiteMass
  apply Finset.sum_equiv roots.forgetPadding (fun _ => by simp)
  intro state _
  have sameWeight :
      productWeight roots.paddedWeight state = productWeight roots.weight (roots.forgetPadding state) := by
    unfold productWeight
    rw [Fintype.prod_sum_type]
    simp only [paddedWeight, Finset.prod_const_one, mul_one]
    rfl
  rw [sameWeight]
  rfl

theorem padded_kernel_eq (roots : Presentation model) (retained : V → Prop) (row : Valuation Value) :
    kernelMass roots.paddedSCM.toModel roots.paddedLaw retained row =
      kernelMass model.mechanism.toModel model.law retained row := by
  classical
  let event (s : model.State) :=
    ∀ x, retained x → runHard model.mechanism.toModel s (clampOutside retained row) x = row x
  change mass roots.paddedLaw (fun s => ∀ x, retained x →
    runHard roots.paddedSCM.toModel s (clampOutside retained row) x = row x) =
      mass model.law event
  rw [← roots.padded_mass_pullback_eq event]
  simp only [roots.padded_hard_eq, event]

theorem padded_observed_eq (roots : Presentation model) (row : Valuation Value) :
    observedMass roots.paddedSCM.toModel roots.paddedLaw row = observedMass model.mechanism.toModel model.law row := by
  let event (s : model.State) := ∀ x, runHard model.mechanism.toModel s (fun _ => none) x = row x
  change mass roots.paddedLaw (fun s => ∀ x, runHard roots.paddedSCM.toModel s (fun _ => none) x = row x) =
    mass model.law event
  rw [← roots.padded_mass_pullback_eq event]
  simp only [roots.padded_hard_eq, event]

theorem padded_term_probability_eq (roots : Presentation model) (atoms : List (TermAtom Value graph)) :
    mass roots.paddedLaw (fun state => termEventHolds roots.paddedSCM.toModel state atoms) =
      termProbability model atoms := by
  let event (s : model.State) := termEventHolds model.mechanism.toModel s atoms
  change mass roots.paddedLaw (fun state => termEventHolds roots.paddedSCM.toModel state atoms) = mass model.law event
  rw [← roots.padded_mass_pullback_eq event]
  simp only [termEventHolds, event, roots.padded_term_eq]

#print axioms padded_mass_pullback_eq
#print axioms padded_kernel_eq
#print axioms padded_term_probability_eq

end CtfLean.CliqueRootRecording.Presentation
