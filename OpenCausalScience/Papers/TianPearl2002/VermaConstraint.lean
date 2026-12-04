module
public import OpenCausalScience.Probability.FiniteSummation

/-! Tian and Pearl (UAI 2002), Figure 1(a) and Equation (1). The observed
marginal factors as P(a)P(c|b) times the latent mixture for b,d. -/

namespace OpenCausalScience.Papers.TianPearl2002.VermaConstraint

open Probability.FiniteSummation

@[expose] public section

variable {A B C D U : Type}

structure Model (A B C D U : Type) where
  hidden : U → Rat
  first : A → Rat
  second : A → U → B → Rat
  third : B → C → Rat
  fourth : C → U → D → Rat

variable (m : Model A B C D U) (latent : List U)

def secondGivenFirst (a : A) (b : B) : Rat :=
  sumOver latent (fun u => m.hidden u * m.second a u b)

def observedABC (a : A) (b : B) (c : C) : Rat :=
  (m.first a * m.third b c) * secondGivenFirst m latent a b

def observedABCD (a : A) (b : B) (c : C) (d : D) : Rat :=
  (m.first a * m.third b c) *
    sumOver latent (fun u => m.hidden u * m.second a u b * m.fourth c u d)

def observableFunctional (states : List B) (a : A) (c : C) (d : D) : Rat :=
  sumOver states (fun b => (observedABCD m latent a b c d / observedABC m latent a b c) *
    secondGivenFirst m latent a b)

/-- The observable expression is independent of a. Normalization is needed
for the second node's row and every conditioning cell must be supported. -/
theorem verma_constraint (states : List B) (a : A) (c : C) (d : D)
    (normalize : ∀ u ∈ latent, sumOver states (m.second a u) = 1)
    (factorSupport : ∀ b ∈ states, m.first a * m.third b c ≠ 0)
    (secondSupport : ∀ b ∈ states, secondGivenFirst m latent a b ≠ 0) :
    observableFunctional m latent states a c d =
      sumOver latent (fun u => m.hidden u * m.fourth c u d) := by
  unfold observableFunctional
  calc
    _ = sumOver states (fun b => sumOver latent (fun u =>
          m.hidden u * m.second a u b * m.fourth c u d)) := by
      apply sum_congr
      intro b hb
      unfold observedABCD observedABC
      rw [scaled_ratio _ _ _ (factorSupport b hb), Rat.div_mul_cancel (secondSupport b hb)]
    _ = _ := by
      rw [sum_swap]
      apply sum_congr
      intro u hu
      rw [sum_congr states _ (fun b => (m.hidden u * m.fourth c u d) * m.second a u b) (by
        intro b _
        grind)]
      rw [sum_mul_left, normalize u hu, Rat.mul_one]

end
end OpenCausalScience.Papers.TianPearl2002.VermaConstraint
