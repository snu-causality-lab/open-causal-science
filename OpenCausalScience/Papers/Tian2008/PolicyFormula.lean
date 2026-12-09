module
public import OpenCausalScience.Probability.FiniteSummation

/-! # Finite policy reduction for Tian (2008), Figure 3

The policies replace the X1 and X3 mechanisms with g1(Z1) and g3(Z3).
The normalized X2 replacement can be any kernel of Z2. Figure 3(b)
removes X2 from the parents of X3, so summing over X2, Z2 and U1
eliminates their factors from the policy outcome mass. These are the
reductions in Equations (38)–(41) on this graph.
Source: https://proceedings.mlr.press/r6/tian08a.html
-/

namespace OpenCausalScience.Papers.Tian2008.PolicyFormula

open Probability.FiniteSummation

@[expose] public section

variable {Z1 X1 Z2 X2 Z3 X3 Y U1 U2 : Type}

/-- State lists and factors that enter Figure 3(b)'s policy law.
The deterministic replacements at X1 and X3 are passed separately. -/
structure Factors (Z1 X1 Z2 X2 Z3 X3 Y U1 U2 : Type) where
  z1States : List Z1
  z2States : List Z2
  x2States : List X2
  z3States : List Z3
  u1States : List U1
  u2States : List U2
  z1Mass : Z1 → Rat
  u1Mass : U1 → Rat
  u2Mass : U2 → Rat
  z2Mass : X1 → U1 → Z2 → Rat
  z3Mass : U2 → Z3 → Rat
  outcomeMass : X1 → X3 → Z3 → Y → Rat

namespace Factors

variable (f : Factors Z1 X1 Z2 X2 Z3 X3 Y U1 U2)

/-- Marginal of the root-plus-latent mechanism for Z3 in Eq. (40). -/
def z3Marginal (z3 : Z3) : Rat :=
  sumOver f.u2States fun u2 => f.u2Mass u2 * f.z3Mass u2 z3

/-- Expanded policy mass with the deterministic X1 and X3 substitutions. -/
def policyMass (g1 : Z1 → X1) (g3 : Z3 → X3) (k2 : Z2 → X2 → Rat) (y : Y) : Rat :=
  sumOver f.z1States fun z1 => f.z1Mass z1 *
    sumOver f.z3States fun z3 =>
      sumOver f.u2States fun u2 => (f.u2Mass u2 * f.z3Mass u2 z3) *
        (f.outcomeMass (g1 z1) (g3 z3) z3 y *
          sumOver f.u1States fun u1 => f.u1Mass u1 *
            sumOver f.z2States fun z2 => f.z2Mass (g1 z1) u1 z2 *
              sumOver f.x2States (k2 z2))

/-- Equation (41) in mechanism form. -/
def reducedPolicyMass (g1 : Z1 → X1) (g3 : Z3 → X3) (y : Y) : Rat :=
  sumOver f.z1States fun z1 => f.z1Mass z1 *
    sumOver f.z3States fun z3 => f.outcomeMass (g1 z1) (g3 z3) z3 y * f.z3Marginal z3

theorem policy_mass_eq (g1 : Z1 → X1) (g3 : Z3 → X3) (k2 : Z2 → X2 → Rat) (y : Y)
    (u1Normalized : sumOver f.u1States f.u1Mass = 1)
    (z2Normalized : ∀ x1 u1, sumOver f.z2States (f.z2Mass x1 u1) = 1)
    (k2Normalized : ∀ z2, sumOver f.x2States (k2 z2) = 1) :
    f.policyMass g1 g3 k2 y = f.reducedPolicyMass g1 g3 y := by
  have discarded (z1 : Z1) :
      (sumOver f.u1States fun u1 => f.u1Mass u1 *
        sumOver f.z2States fun z2 => f.z2Mass (g1 z1) u1 z2 *
          sumOver f.x2States (k2 z2)) = 1 := by
    simp only [k2Normalized, Rat.mul_one, z2Normalized, u1Normalized]
  unfold policyMass reducedPolicyMass
  simp only [discarded, Rat.mul_one, sum_mul_right, z3Marginal]
  apply sum_congr
  intro z1 _
  apply congrArg (f.z1Mass z1 * ·)
  apply sum_congr
  intro z3 _
  exact Rat.mul_comm _ _

/-- The observational context cancels in P(y | x1, x3, z3) whenever it
has positive mass. 'context' is the factor of the marginal joint cell
P(y, x1, x3, z3) that is independent of the value of Y. -/
def outcomeConditional (outcomes : List Y) (context : X1 → X3 → Z3 → Rat)
    (x1 : X1) (x3 : X3) (z3 : Z3) (y : Y) : Rat :=
  (f.outcomeMass x1 x3 z3 y * context x1 x3 z3) /
    sumOver outcomes (fun value => f.outcomeMass x1 x3 z3 value * context x1 x3 z3)

theorem outcome_conditional_eq (outcomes : List Y) (context : X1 → X3 → Z3 → Rat)
    (x1 : X1) (x3 : X3) (z3 : Z3) (y : Y)
    (normalized : sumOver outcomes (f.outcomeMass x1 x3 z3) = 1)
    (supported : context x1 x3 z3 ≠ 0) :
    f.outcomeConditional outcomes context x1 x3 z3 y = f.outcomeMass x1 x3 z3 y := by
  rw [outcomeConditional, sum_mul_right, normalized, Rat.one_mul, Rat.div_def, Rat.mul_assoc,
    Rat.mul_inv_cancel _ supported, Rat.mul_one]

/-- The reduced mass expressed with the supported observational
conditional. The context factors come from the observed marginal joint
law P(y, x1, x3, z3). -/
theorem policy_mass_eq_observational_formula (g1 : Z1 → X1) (g3 : Z3 → X3)
    (k2 : Z2 → X2 → Rat) (y : Y) (outcomes : List Y) (context : X1 → X3 → Z3 → Rat)
    (u1Normalized : sumOver f.u1States f.u1Mass = 1)
    (z2Normalized : ∀ x1 u1, sumOver f.z2States (f.z2Mass x1 u1) = 1)
    (k2Normalized : ∀ z2, sumOver f.x2States (k2 z2) = 1)
    (outcomeNormalized : ∀ x1 x3 z3, sumOver outcomes (f.outcomeMass x1 x3 z3) = 1)
    (supported : ∀ z1 ∈ f.z1States, ∀ z3 ∈ f.z3States, context (g1 z1) (g3 z3) z3 ≠ 0) :
    f.policyMass g1 g3 k2 y =
      sumOver f.z1States (fun z1 => f.z1Mass z1 *
        sumOver f.z3States (fun z3 =>
          f.outcomeConditional outcomes context (g1 z1) (g3 z3) z3 y * f.z3Marginal z3)) := by
  rw [f.policy_mass_eq g1 g3 k2 y u1Normalized z2Normalized k2Normalized]
  unfold reducedPolicyMass
  apply sum_congr
  intro z1 hz1
  apply congrArg (f.z1Mass z1 * ·)
  apply sum_congr
  intro z3 hz3
  rw [f.outcome_conditional_eq outcomes context _ _ _ _ (outcomeNormalized _ _ _)
    (supported z1 hz1 z3 hz3)]

end Factors
end
end OpenCausalScience.Papers.Tian2008.PolicyFormula
