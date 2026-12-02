module
public import OpenCausalScience.Probability.FiniteSummation

/-! Finite root contexts and latent variables. In a probability model the
state lists enumerate the supports and the kernels are normalized. The
intervention formula removes the treatment kernel. -/

namespace OpenCausalScience.Identification.FiniteContextMixture

open Probability.FiniteSummation

@[expose] public section

variable {C L X Y : Type}

/-- The two root weights factor. The other kernels have parents (context, latent)
and (context, latent, treatment), respectively. -/
structure Model (C L X Y : Type) where
  contextWeight : C → Rat
  latentWeight : L → Rat
  treatment : C → L → X → Rat
  outcome : C → L → X → Y → Rat

variable (m : Model C L X Y)

def contextEffect (latent : List L) (c : C) (x : X) (y : Y) : Rat :=
  sumOver latent (fun l => m.latentWeight l * m.outcome c l x y)

def intervention (contexts : List C) (latent : List L) (x : X) (y : Y) : Rat :=
  sumOver contexts (fun c => m.contextWeight c * contextEffect m latent c x y)

/-- Joint observational mass of treatment and outcome conditional on the root context. -/
def contextCell (latent : List L) (c : C) (x : X) (y : Y) : Rat :=
  sumOver latent (fun l => m.latentWeight l * m.treatment c l x * m.outcome c l x y)

def treatmentCell (latent : List L) (c : C) (x : X) : Rat :=
  sumOver latent (fun l => m.latentWeight l * m.treatment c l x)

theorem intervention_eq_mixture (contexts : List C) (latent : List L) (x : X) (y : Y)
    (recover : C → Rat)
    (correct : ∀ c ∈ contexts, contextEffect m latent c x y = recover c) :
    intervention m contexts latent x y = sumOver contexts (fun c => m.contextWeight c * recover c) :=
  sum_congr _ _ _ (fun c hc => congrArg (m.contextWeight c * ·) (correct c hc))

theorem intervention_eq_of_same_contexts (first second : Model C L X Y)
    (contexts : List C) (latent : List L) (x : X) (y : Y)
    (weights : ∀ c ∈ contexts, first.contextWeight c = second.contextWeight c)
    (effects : ∀ c ∈ contexts, contextEffect first latent c x y = contextEffect second latent c x y) :
    intervention first contexts latent x y = intervention second contexts latent x y := by
  apply sum_congr
  intro c hc
  rw [weights c hc, effects c hc]

/-- If a treatment cell does not depend on the latent parent in a context,
the observational conditional equals that context's interventional cell. -/
theorem contextEffect_eq_conditional_of_inactive_treatment_parent (latent : List L)
    (c : C) (x : X) (y : Y) (p : Rat)
    (norm : sumOver latent m.latentWeight = 1)
    (inactive : ∀ l ∈ latent, m.treatment c l x = p) (support : p ≠ 0) :
    contextEffect m latent c x y = contextCell m latent c x y / treatmentCell m latent c x := by
  have denominator : treatmentCell m latent c x = p := by
    unfold treatmentCell
    rw [sum_congr _ _ (fun l => m.latentWeight l * p)
      (fun l hl => congrArg (m.latentWeight l * ·) (inactive l hl))]
    rw [sum_mul_right, norm, Rat.one_mul]
  have numerator : contextCell m latent c x y = contextEffect m latent c x y * p := by
    unfold contextCell contextEffect
    rw [← sum_mul_right]
    apply sum_congr
    intro l hl
    rw [inactive l hl]
    grind
  rw [denominator, numerator, Rat.mul_div_cancel support]

/-- If the outcome mechanism ignores treatment in a context, the context
intervention agrees with the observed outcome after summing out treatment. -/
theorem contextEffect_eq_outcome_marginal_of_inactive_treatment (latent : List L)
    (treatments : List X) (c : C) (x : X) (y : Y)
    (inactive : ∀ l ∈ latent, ∀ x' ∈ treatments, m.outcome c l x' y = m.outcome c l x y)
    (norm : ∀ l ∈ latent, sumOver treatments (m.treatment c l) = 1) :
    contextEffect m latent c x y =
      sumOver latent (fun l => sumOver treatments
        (fun x' => m.latentWeight l * m.treatment c l x' * m.outcome c l x' y)) := by
  apply sum_congr
  intro l hl
  rw [sum_congr _ _ (fun x' => (m.latentWeight l * m.outcome c l x y) * m.treatment c l x')
    (by
      intro x' hx'
      rw [inactive l hl x' hx']
      grind)]
  rw [sum_mul_left, norm l hl, Rat.mul_one]

end
end OpenCausalScience.Identification.FiniteContextMixture
