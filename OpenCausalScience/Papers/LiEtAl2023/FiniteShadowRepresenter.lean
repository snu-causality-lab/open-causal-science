module
public import OpenCausalScience.Probability.FiniteSummation

/-! Li, Miao and Tchetgen Tchetgen (JRSS B, 2023), Assumption 2 and Corollary 1.
https://doi.org/10.1093/jrsssb/qkad047
Finite rational response tables, with an observed representer equation and a
conditional independence expressed by cross products of joint cells. -/

namespace OpenCausalScience.Papers.LiEtAl2023.FiniteShadowRepresenter

open OpenCausalScience.Probability.FiniteSummation

@[expose] public section

variable {X Y Z : Type}

/-- The two blocks of the observed-data law. `Y` is recorded only for respondents. -/
structure ObservedLaw (X Y Z : Type) where
  respondent : X → Y → Z → Rat
  nonrespondent : X → Z → Rat

/-- The complete cells have arguments `R`, `X`, `Y`, and `Z` in that order. -/
def observe (ys : List Y) (mass : Bool → X → Y → Z → Rat) : ObservedLaw X Y Z where
  respondent := mass true
  nonrespondent x z := sumOver ys (fun y => mass false x y z)

/-- Corollary 1's population mean, summed over the complete-data law. -/
def fullMean (xs : List X) (ys : List Y) (zs : List Z)
    (mass : Bool → X → Y → Z → Rat) (τ : X → Y → Rat) : Rat :=
  sumOver xs (fun x => sumOver ys (fun y =>
    sumOver zs (mass true x y) * τ x y + sumOver zs (mass false x y) * τ x y))

/-- Corollary 1's observed-data functional for a candidate representer `δ`. -/
def observedMean (xs : List X) (ys : List Y) (zs : List Z)
    (obs : ObservedLaw X Y Z) (τ : X → Y → Rat) (δ : X → Z → Rat) : Rat :=
  sumOver xs (fun x =>
    sumOver ys (fun y => sumOver zs (obs.respondent x y) * τ x y) +
    sumOver zs (fun z => obs.nonrespondent x z * δ x z))

/-- Assumption 2 with the respondent conditioning mass cleared from both sides. -/
def IsRepresenter (xs : List X) (ys : List Y) (zs : List Z)
    (obs : ObservedLaw X Y Z) (τ : X → Y → Rat) (δ : X → Z → Rat) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys,
    sumOver zs (fun z => obs.respondent x y z * δ x z) =
      sumOver zs (obs.respondent x y) * τ x y

/-- The independence part of the shadow-variable assumption, `Z ⟂ R | (X,Y)`. -/
def ShadowIndependent (xs : List X) (ys : List Y) (zs : List Z)
    (mass : Bool → X → Y → Z → Rat) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, ∀ z ∈ zs,
    mass false x y z * sumOver zs (mass true x y) =
      mass true x y z * sumOver zs (mass false x y)

private theorem sum_add (values : List X) (f g : X → Rat) :
    sumOver values (fun x => f x + g x) = sumOver values f + sumOver values g := by
  induction values with
  | nil => simp [sumOver, Rat.zero_add]
  | cons x rest ih =>
      simp only [sumOver, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ac_rfl

private theorem sum_comm (xs : List X) (ys : List Y) (f : X → Y → Rat) :
    sumOver xs (fun x => sumOver ys (f x)) = sumOver ys (fun y => sumOver xs (fun x => f x y)) := by
  induction xs with
  | nil =>
      change 0 = sumOver ys (fun _ => 0)
      induction ys with
      | nil => rfl
      | cons y rest ih =>
          change 0 = (0 : Rat) + sumOver rest (fun _ => 0)
          rw [← ih, Rat.zero_add]
  | cons x rest ih =>
      change sumOver ys (f x) + sumOver rest (fun x => sumOver ys (f x)) =
        sumOver ys (fun y => f x y + sumOver rest (fun x => f x y))
      rw [sum_add, ih]

/-- Any representer gives the same population mean under the shadow independence
and response positivity assumptions. -/
theorem mean_eq_observed (xs : List X) (ys : List Y) (zs : List Z)
    (mass : Bool → X → Y → Z → Rat) (τ : X → Y → Rat) (δ : X → Z → Rat)
    (shadow : ShadowIndependent xs ys zs mass)
    (positive : ∀ x ∈ xs, ∀ y ∈ ys, 0 < sumOver zs (mass true x y))
    (representer : IsRepresenter xs ys zs (observe ys mass) τ δ) :
    fullMean xs ys zs mass τ = observedMean xs ys zs (observe ys mass) τ δ := by
  have missing (x : X) (hx : x ∈ xs) (y : Y) (hy : y ∈ ys) :
      sumOver zs (mass false x y) * τ x y = sumOver zs (fun z => mass false x y z * δ x z) := by
    let responded := sumOver zs (mass true x y)
    let absent := sumOver zs (mass false x y)
    have hp : responded ≠ 0 := Rat.ne_of_gt (positive x hx y hy)
    have hr : sumOver zs (fun z => mass true x y z * δ x z) = responded * τ x y :=
      representer x hx y hy
    have weighted : sumOver zs (fun z => mass false x y z * δ x z) * responded =
        (absent * τ x y) * responded := calc
      _ = sumOver zs (fun z => (mass false x y z * responded) * δ x z) := by
        rw [← sum_mul_right]
        apply sum_congr
        intro z _
        rw [Rat.mul_assoc, Rat.mul_comm (δ x z) responded, ← Rat.mul_assoc]
      _ = sumOver zs (fun z => (mass true x y z * absent) * δ x z) := by
        apply sum_congr
        intro z hz
        rw [shadow x hx y hy z hz]
      _ = sumOver zs (fun z => mass true x y z * δ x z) * absent := by
        rw [← sum_mul_right]
        apply sum_congr
        intro z _
        rw [Rat.mul_assoc, Rat.mul_comm absent (δ x z), ← Rat.mul_assoc]
      _ = _ := by
        rw [hr, Rat.mul_comm (responded * τ x y) absent, Rat.mul_assoc,
          Rat.mul_comm responded (τ x y)]
    have divided := congrArg (fun v : Rat => v / responded) weighted
    simpa only [Rat.mul_div_cancel hp] using divided.symm
  unfold fullMean observedMean
  apply sum_congr
  intro x hx
  rw [sum_add]
  congr 1
  calc
    _ = sumOver ys (fun y => sumOver zs (fun z => mass false x y z * δ x z)) :=
      sum_congr _ _ _ (missing x hx)
    _ = sumOver zs (fun z => sumOver ys (fun y => mass false x y z * δ x z)) := sum_comm _ _ _
    _ = _ := by simp only [sum_mul_right, observe]

/-- Equal observed response tables give equal full-data means, even if the complete
laws or the solutions to the representer equation differ. -/
theorem same_observed_eq_mean (xs : List X) (ys : List Y) (zs : List Z)
    (first second : Bool → X → Y → Z → Rat) (τ : X → Y → Rat)
    (same : observe ys first = observe ys second)
    (firstShadow : ShadowIndependent xs ys zs first)
    (secondShadow : ShadowIndependent xs ys zs second)
    (firstPositive : ∀ x ∈ xs, ∀ y ∈ ys, 0 < sumOver zs (first true x y))
    (secondPositive : ∀ x ∈ xs, ∀ y ∈ ys, 0 < sumOver zs (second true x y))
    (representer : ∃ δ, IsRepresenter xs ys zs (observe ys first) τ δ) :
    fullMean xs ys zs first τ = fullMean xs ys zs second τ := by
  obtain ⟨δ, firstRep⟩ := representer
  have secondRep := same ▸ firstRep
  rw [mean_eq_observed xs ys zs first τ δ firstShadow firstPositive firstRep,
    mean_eq_observed xs ys zs second τ δ secondShadow secondPositive secondRep, same]

namespace FiniteIllustration

inductive Outcome where
  | low | middle | high

def outcomes : List Outcome := [.low, .middle, .high]
def proxies : List Bool := [false, true]

def value (_ : Unit) : Outcome → Rat
  | .low => 0
  | .middle => 1/2
  | .high => 1

/-- Both models share the respondent outcome masses and the shadow kernel. -/
def exampleMass (alternative responded : Bool) (_ : Unit) (y : Outcome) (z : Bool) : Rat :=
  let zOne : Rat := match y with
    | .low => 1/4
    | .middle => 1/2
    | .high => 3/4
  let missingMass : Rat := match alternative, y with
    | false, _ => 1/6
    | true, .low | true, .high => 1/8
    | true, .middle => 1/4
  (if responded then 1/6 else missingMass) * (if z then zOne else 1 - zOne)

private def delta (_ : Unit) (z : Bool) : Rat := if z then 3/2 else -1/2

private theorem valid_shadow (alternative : Bool) :
    ShadowIndependent [()] outcomes proxies (exampleMass alternative) := by
  intro x _ y _ z _
  cases x
  cases alternative <;> cases y <;> cases z <;> decide +kernel

private theorem valid_response (alternative : Bool) :
    ∀ x ∈ [()], ∀ y ∈ outcomes, 0 < sumOver proxies (exampleMass alternative true x y) := by
  intro x _ y _
  cases x
  cases alternative <;> cases y <;> decide +kernel

private theorem valid_representer :
    IsRepresenter [()] outcomes proxies (observe outcomes (exampleMass false)) value delta := by
  intro x _ y _
  cases x
  cases y <;> decide +kernel

private theorem same_observed : observe outcomes (exampleMass false) =
    observe outcomes (exampleMass true) := by
  change ObservedLaw.mk (exampleMass false true) _ =
    ObservedLaw.mk (exampleMass true true) _
  congr 1
  funext x z
  cases x
  cases z <;> decide +kernel

/-- Each table defines a strictly positive probability distribution. -/
theorem probability_laws (alternative : Bool) :
    (∀ r x y z, 0 < exampleMass alternative r x y z) ∧
    sumOver [false, true] (fun r => sumOver outcomes (fun y =>
      sumOver proxies (exampleMass alternative r () y))) = 1 := by
  constructor
  · intro r x y z
    cases x
    cases alternative <;> cases r <;> cases y <;> cases z <;> decide +kernel
  · cases alternative <;> decide +kernel

/-- A finite analogue of Example 1, with identical observed laws and different
full laws. Corollary 1 gives the same outcome mean of one half in both models. -/
theorem same_observed_different_full_laws :
    observe outcomes (exampleMass false) = observe outcomes (exampleMass true) ∧
    exampleMass false ≠ exampleMass true ∧
    fullMean [()] outcomes proxies (exampleMass false) value = 1/2 ∧
    fullMean [()] outcomes proxies (exampleMass true) value = 1/2 := by
  refine ⟨same_observed, ?_, ?_, ?_⟩
  · intro equal
    have cell := congrArg (fun mass => mass false () .low true) equal
    exact (by decide +kernel : exampleMass false false () .low true ≠
      exampleMass true false () .low true) cell
  · rw [mean_eq_observed [()] outcomes proxies _ value delta (valid_shadow false)
      (valid_response false) valid_representer]
    decide +kernel
  · rw [← same_observed_eq_mean [()] outcomes proxies _ _ value same_observed
      (valid_shadow false) (valid_shadow true) (valid_response false) (valid_response true)
      ⟨delta, valid_representer⟩]
    decide +kernel

end FiniteIllustration

end
end OpenCausalScience.Papers.LiEtAl2023.FiniteShadowRepresenter
