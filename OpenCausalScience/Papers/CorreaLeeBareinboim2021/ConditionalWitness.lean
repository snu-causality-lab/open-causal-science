module
public import Std

/-! # Conditioning coordinates in the c-gID completeness argument

Kivva, Etesami and Kiyavash (2023), supplement §2.2, compare
the older two-switch calculation retaining `X₁` with one omitting
it. The finite example below evaluates both expressions.

Correa, Lee and Bareinboim's March 2025 R-79, equations (77) and
(78), use a different one-coordinate replacement with path bits.
The two identities below verify that calculation at a fixed
assignment of the other coordinates. A separate finite calculation
checks whether the marginal-ratio choice in (65) follows from
positivity and normalization alone.

Sources:
https://proceedings.mlr.press/v216/kivva23a/kivva23a-supp.pdf#page=36
https://causalai.net/r79.pdf#page=20
-/

namespace OpenCausalScience.Papers.CorreaLeeBareinboim2021.ConditionalWitness

@[expose] public section

def bits : List Bool := [false, true]

/-- The switched X₀ and Y are set to true or retain their original
values. The target event also includes the unchanged variable X₁. -/
def twoSwitchEvent (x₀ x₁ y sx sy : Bool) : Bool :=
  (sx || x₀) && x₁ && (sy || y)

/-- Five independent fair bits give a normalized positive base law.
Count the event directly by enumerating all original cells and
both switches. -/
def twoSwitchMass : Rat :=
  ((bits.flatMap fun x₀ =>
    bits.flatMap fun x₁ =>
      bits.flatMap fun y =>
        bits.flatMap fun sx =>
          bits.map fun sy => if twoSwitchEvent x₀ x₁ y sx sy then (1 / 32 : Rat) else 0).sum)

theorem retained_evidence_value : twoSwitchMass = 9 / 32 := by decide +kernel

theorem retained_evidence_mixture :
    twoSwitchMass = (1 / 4 : Rat) * (1 / 8 + 1 / 4 + 1 / 4 + 1 / 2) := by decide +kernel

theorem omitted_evidence_mixture_disagrees :
    twoSwitchMass ≠ (1 / 4 : Rat) * (1 / 8 + 1 / 2 + 1 / 4 + 1) := by decide +kernel

/-- Marginalize the original coordinate and the overwrite switch. `q`
is already restricted to the fixed residual assignment. The weight
includes the relevant event of the newly added path bits. -/
def overwriteMass (q weight : Bool → Rat) : Rat :=
  (bits.map fun original =>
    (bits.map fun overwrite =>
      if original || overwrite then q original * weight overwrite else 0).sum).sum

theorem overwrite_mass_eq (q weight : Bool → Rat) :
    overwriteMass q weight =
      q true * (weight false + weight true) + q false * weight true := by
  simp [overwriteMass, bits, Rat.add_zero, Rat.mul_add, Rat.add_comm]

theorem revised_numerator_and_denominator
    (q : Bool → Bool → Rat) (jointWeight conditionWeight : Bool → Rat) :
    overwriteMass (fun x => q x true) jointWeight =
      q true true * (jointWeight false + jointWeight true) +
        q false true * jointWeight true ∧
    overwriteMass (fun x => q x false + q x true) conditionWeight =
      (q true false + q true true) * (conditionWeight false + conditionWeight true) +
        (q false false + q false true) * conditionWeight true :=
  ⟨overwrite_mass_eq _ _, overwrite_mass_eq _ _⟩

def labels : List (Fin 4) := List.finRange 4

def uniform (_x _y : Fin 4) : Rat := 1 / 16

def blockMass (x y : Fin 4) : Rat :=
  if x.val < 2 && y.val < 2 then 3 / 32
  else if x.val ≥ 2 && y.val ≥ 2 then 1 / 32
  else 1 / 16

def gridMass (p : Fin 4 → Fin 4 → Rat) : Rat :=
  (labels.map fun x => (labels.map (p x)).sum).sum

def changeFirst (p : Fin 4 → Fin 4 → Rat) (x y : Fin 4) : Rat :=
  ((labels.filter (· != x)).map fun other => p other y).sum

def changeSecond (p : Fin 4 → Fin 4 → Rat) (x y : Fin 4) : Rat :=
  ((labels.filter (· != y)).map fun other => p x other).sum

theorem grid_weights_are_positive_distributions :
    gridMass uniform = 1 ∧ gridMass blockMass = 1 ∧
      ∀ x y, 0 < uniform x y ∧ 0 < blockMass x y := by decide +kernel

theorem grid_distributions_disagree : blockMass 0 0 > uniform 0 0 := by decide +kernel

/-- At every increased cell both possible one-coordinate complement
events also increase. The comparison uses masses, so all related
ratios have the same strict inequalities under positive support. -/
theorem complement_choice_does_not_follow_from_positive_normalization :
    ∀ x y, uniform x y < blockMass x y →
      changeFirst uniform x y < changeFirst blockMass x y ∧
        changeSecond uniform x y < changeSecond blockMass x y := by decide +kernel

end

end OpenCausalScience.Papers.CorreaLeeBareinboim2021.ConditionalWitness
