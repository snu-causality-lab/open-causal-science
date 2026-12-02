module
public import OpenCausalScience.Identification.FiniteContextMixture

/-! Tikka, Hyttinen and Karvanen (NeurIPS 2019), Figure 1 and equation (1).
The two context labels disable different parent edges. -/

namespace OpenCausalScience.Papers.TikkaEtAl2019.ContextIdentification

open Identification.FiniteContextMixture
open Probability.FiniteSummation

@[expose] public section

variable {L X Y : Type}

/-- At A=0 the treatment ignores L. At A=1 the outcome ignores X. -/
theorem figure1_identification (m : Model Bool L X Y) (latent : List L)
    (treatments : List X) (x : X) (y : Y) (p : Rat)
    (latent_normalized : sumOver latent m.latentWeight = 1)
    (treatment_inactive : ∀ l ∈ latent, m.treatment false l x = p) (support : p ≠ 0)
    (outcome_inactive : ∀ l ∈ latent, ∀ x' ∈ treatments,
      m.outcome true l x' y = m.outcome true l x y)
    (treatment_normalized : ∀ l ∈ latent, sumOver treatments (m.treatment true l) = 1) :
    intervention m [false, true] latent x y =
      m.contextWeight false * (contextCell m latent false x y / treatmentCell m latent false x) +
        m.contextWeight true * sumOver treatments (fun x' => contextCell m latent true x' y) := by
  have h0 := contextEffect_eq_conditional_of_inactive_treatment_parent m latent false x y p
    latent_normalized treatment_inactive support
  have h1 := contextEffect_eq_outcome_marginal_of_inactive_treatment m latent treatments true x y
    outcome_inactive treatment_normalized
  rw [sum_swap] at h1
  change m.contextWeight false * contextEffect m latent false x y +
    (m.contextWeight true * contextEffect m latent true x y + 0) = _
  rw [Rat.add_zero, h0, h1]
  rfl

namespace UnlabelledExample

def states : List Bool := [false, true]

/-- Both models use the Figure 1 DAG. Neither imposes the two edge labels. -/
def model (second : Bool) : Model Bool Bool Bool Bool where
  contextWeight _ := 1/2
  latentWeight _ := 1/2
  treatment a l x :=
    let p : Rat := if a then (if l then 2/3 else 1/3) else if l then 3/4 else 1/4
    if x then p else 1-p
  outcome a l x y :=
    let base : Rat := 1/4 + (if a then 1/8 else 0) + (if l then 1/8 else 0) +
      (if x then 1/8 else 0)
    let shift : Rat := if second && a && x then (if l then -1/16 else 1/8) else 0
    if y then base + shift else 1 - (base + shift)

theorem kernels_positive (second a l x y : Bool) :
    0 < (model second).treatment a l x ∧ 0 < (model second).outcome a l x y := by
  cases second <;> cases a <;> cases l <;> cases x <;> cases y <;> decide +kernel

theorem kernels_normalized (second a l x : Bool) :
    sumOver states ((model second).treatment a l) = 1 ∧
      sumOver states ((model second).outcome a l x) = 1 := by
  cases second <;> cases a <;> cases l <;> cases x <;> decide +kernel

theorem same_observed_different_effect :
    (∀ a x y, (model false).contextWeight a * contextCell (model false) states a x y =
      (model true).contextWeight a * contextCell (model true) states a x y) ∧
      intervention (model false) states states true true = 1/2 ∧
      intervention (model true) states states true true = 33/64 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  intro a x y
  cases a <;> cases x <;> cases y <;> decide +kernel

end UnlabelledExample

end
end OpenCausalScience.Papers.TikkaEtAl2019.ContextIdentification
