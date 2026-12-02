module
public import OpenCausalScience.Identification.FiniteContextMixture

/-! Mokhtarian, Jamshidi, Etesami and Kiyavash (AISTATS 2022), Theorem 1.
The root-context mixture is the sufficiency step. A confounded bow in one
context need not preclude identification when an outcome mechanism is shared. -/

namespace OpenCausalScience.Papers.MokhtarianEtAl2022.RootControls

open Identification.FiniteContextMixture
open Probability.FiniteSummation

@[expose] public section

/-- Sufficiency: context effects identified in two models with the same
context weights give the same unstratified effect. -/
theorem sufficient_of_context_functions {C L X Y : Type}
    (first second : Model C L X Y) (contexts : List C) (latent : List L) (x : X) (y : Y)
    (recover : C → Rat)
    (weight_eq : ∀ c ∈ contexts, first.contextWeight c = second.contextWeight c)
    (first_recovery : ∀ c ∈ contexts, contextEffect first latent c x y = recover c)
    (second_recovery : ∀ c ∈ contexts, contextEffect second latent c x y = recover c) :
    intervention first contexts latent x y = intervention second contexts latent x y :=
  intervention_eq_of_same_contexts first second contexts latent x y weight_eq
    (fun c hc => (first_recovery c hc).trans (second_recovery c hc).symm)

def binary : List Bool := [false, true]

/-- A context absent from the outcome kernel does not modify the effect.
If the treatment also ignores the latent variable in context zero, that
single observed stratum gives the overall effect. -/
theorem effect_from_context_zero {L X Y : Type} (m : Model Bool L X Y)
    (latent : List L) (x : X) (y : Y) (p : Rat)
    (root_total : sumOver binary m.contextWeight = 1)
    (latent_total : sumOver latent m.latentWeight = 1)
    (inactive : ∀ l ∈ latent, m.treatment false l x = p) (support : p ≠ 0)
    (outcome_invariant : ∀ l ∈ latent, m.outcome true l x y = m.outcome false l x y) :
    intervention m binary latent x y = contextCell m latent false x y / treatmentCell m latent false x := by
  have equal : contextEffect m latent true x y = contextEffect m latent false x y := by
    apply sum_congr
    intro l hl
    rw [outcome_invariant l hl]
  rw [intervention_eq_mixture m binary latent x y (fun _ => contextEffect m latent false x y)
    (fun c _ => by cases c with | false => rfl | true => exact equal)]
  rw [sum_mul_right, root_total, Rat.one_mul]
  exact contextEffect_eq_conditional_of_inactive_treatment_parent m latent false x y p
    latent_total inactive support

/-- Under the stated mechanism restrictions, models with the same observed
context-zero cells agree on the overall effect. -/
theorem same_context_zero_cells_eq_effect {L X Y : Type}
    (first second : Model Bool L X Y) (latent : List L) (x : X) (y : Y)
    (p₁ p₂ : Rat)
    (first_root : sumOver binary first.contextWeight = 1)
    (second_root : sumOver binary second.contextWeight = 1)
    (first_latent : sumOver latent first.latentWeight = 1)
    (second_latent : sumOver latent second.latentWeight = 1)
    (first_inactive : ∀ l ∈ latent, first.treatment false l x = p₁) (first_support : p₁ ≠ 0)
    (second_inactive : ∀ l ∈ latent, second.treatment false l x = p₂) (second_support : p₂ ≠ 0)
    (first_invariant : ∀ l ∈ latent, first.outcome true l x y = first.outcome false l x y)
    (second_invariant : ∀ l ∈ latent, second.outcome true l x y = second.outcome false l x y)
    (joint_eq : contextCell first latent false x y = contextCell second latent false x y)
    (treatment_eq : treatmentCell first latent false x = treatmentCell second latent false x) :
    intervention first binary latent x y = intervention second binary latent x y := by
  rw [effect_from_context_zero first latent x y p₁ first_root first_latent first_inactive
        first_support first_invariant,
      effect_from_context_zero second latent x y p₂ second_root second_latent second_inactive
        second_support second_invariant, joint_eq, treatment_eq]

/-- C and U are independent fair bits. C=0 randomizes the treatment.
The outcome kernel never uses C. -/
def witness (second : Bool) : Model Bool Bool Bool Bool where
  contextWeight _ := 1/2
  latentWeight _ := 1/2
  treatment c l x :=
    let p : Rat := if !c then 1/2 else if l then 3/4 else 1/4
    if x then p else 1-p
  outcome _ l x y :=
    let base : Rat := 1/4 + (if x then 1/8 else 0) + (if l then 1/8 else 0)
    let shift : Rat := if second && x then (if l then -1/24 else 1/8) else 0
    if y then base + shift else 1 - (base + shift)

theorem witness_positive (second c l x y : Bool) :
    0 < (witness second).treatment c l x ∧ 0 < (witness second).outcome c l x y := by
  cases second <;> cases c <;> cases l <;> cases x <;> cases y <;> decide +kernel

theorem witness_normalized (second c l x : Bool) :
    sumOver binary ((witness second).treatment c l) = 1 ∧
      sumOver binary ((witness second).outcome c l x) = 1 := by
  cases second <;> cases c <;> cases l <;> cases x <;> decide +kernel

/-- The context-one graph has the same observed law in both models but
different effects, so it cannot identify the effect from its own data. -/
theorem context_one_nonidentification :
    (∀ x y, contextCell (witness false) binary true x y = contextCell (witness true) binary true x y) ∧
      contextEffect (witness false) binary true true true = 7/16 ∧
      contextEffect (witness true) binary true true true = 23/48 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  intro x y
  cases x <;> cases y <;> decide +kernel

end
end OpenCausalScience.Papers.MokhtarianEtAl2022.RootControls
