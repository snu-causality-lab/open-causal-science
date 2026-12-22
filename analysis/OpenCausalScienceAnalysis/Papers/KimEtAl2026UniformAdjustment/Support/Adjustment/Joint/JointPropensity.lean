import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.FiniteInfluenceVariance
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum

/-! Construct the strict nested-adjustment comparison from a positive finite
joint law of the treatment and the two blocks of covariates. -/

namespace NPAdjustment.JointPropensity

open scoped BigOperators

structure TreatmentTable (Coarse Added Action : Type*)
    [Fintype Coarse] [Fintype Added] [Fintype Action] where
  cell : Coarse → Added → Action → ℝ
  positive : ∀ z d a, 0 < cell z d a
  normalized : ∑ z, ∑ d, ∑ a, cell z d a = 1

namespace TreatmentTable

variable {Coarse Added Action : Type*} [Fintype Coarse] [Fintype Added] [Fintype Action]
variable (law : TreatmentTable Coarse Added Action)

noncomputable def fineMass (z : Coarse) (d : Added) : ℝ := ∑ a, law.cell z d a
noncomputable def coarseMass (z : Coarse) : ℝ := ∑ d, law.fineMass z d

noncomputable def addedGiven (z : Coarse) (d : Added) : ℝ :=
  law.fineMass z d / law.coarseMass z

noncomputable def finePropensity (z : Coarse) (d : Added) (a : Action) : ℝ :=
  law.cell z d a / law.fineMass z d

noncomputable def coarsePropensity (z : Coarse) (a : Action) : ℝ :=
  (∑ d, law.cell z d a) / law.coarseMass z

variable [Nonempty Added] [Nonempty Action]

omit [Nonempty Added] in
private theorem fineMass_pos (z : Coarse) (d : Added) : 0 < law.fineMass z d := by
  unfold fineMass
  let a : Action := Classical.choice inferInstance
  exact Finset.sum_pos' (fun u _ => (law.positive z d u).le)
    ⟨a, Finset.mem_univ a, law.positive z d a⟩

theorem coarseMass_pos (z : Coarse) : 0 < law.coarseMass z := by
  unfold coarseMass
  let d : Added := Classical.choice inferInstance
  exact Finset.sum_pos' (fun u _ => (law.fineMass_pos z u).le)
    ⟨d, Finset.mem_univ d, law.fineMass_pos z d⟩

theorem addedGiven_pos (z : Coarse) (d : Added) : 0 < law.addedGiven z d :=
  div_pos (law.fineMass_pos z d) (law.coarseMass_pos z)

omit [Nonempty Added] in
theorem finePropensity_pos (z : Coarse) (d : Added) (a : Action) :
    0 < law.finePropensity z d a :=
  div_pos (law.positive z d a) (law.fineMass_pos z d)

theorem coarsePropensity_pos (z : Coarse) (a : Action) : 0 < law.coarsePropensity z a := by
  unfold coarsePropensity
  apply div_pos _ (law.coarseMass_pos z)
  let d : Added := Classical.choice inferInstance
  exact Finset.sum_pos' (fun u _ => (law.positive z u a).le)
    ⟨d, Finset.mem_univ d, law.positive z d a⟩

private theorem addedGiven_total (z : Coarse) : ∑ d, law.addedGiven z d = 1 := by
  unfold addedGiven
  rw [← Finset.sum_div]
  exact div_self (law.coarseMass_pos z).ne'

omit [Nonempty Added] in
theorem finePropensity_total (z : Coarse) (d : Added) :
    ∑ a, law.finePropensity z d a = 1 := by
  unfold finePropensity
  rw [← Finset.sum_div]
  exact div_self (law.fineMass_pos z d).ne'

theorem coarsePropensity_total (z : Coarse) : ∑ a, law.coarsePropensity z a = 1 := by
  unfold coarsePropensity
  rw [← Finset.sum_div, Finset.sum_comm]
  exact div_self (law.coarseMass_pos z).ne'

private theorem propensity_tower (z : Coarse) (a : Action) :
    average (law.addedGiven z) (fun d => law.finePropensity z d a) = law.coarsePropensity z a := by
  unfold average addedGiven finePropensity coarsePropensity
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  field_simp [(law.fineMass_pos z d).ne', (law.coarseMass_pos z).ne']

/-- The original treatment-covariate law extended by an independent fair outcome. -/
noncomputable def fairOutcomeCell (z : Coarse) (d : Added) (a : Action) (_b : Bool) : ℝ :=
  law.cell z d a / 2

omit [Nonempty Added] [Nonempty Action] in
/-- The new model is a genuine positive probability table. -/
theorem fairOutcome_law :
    (∀ z d a b, 0 < law.fairOutcomeCell z d a b) ∧
    (∑ z, ∑ d, ∑ a, ∑ b, law.fairOutcomeCell z d a b) = 1 := by
  constructor
  · intro z d a b
    exact div_pos (law.positive z d a) (by norm_num)
  · have hs (z : Coarse) (d : Added) (a : Action) :
        ∑ b, law.fairOutcomeCell z d a b = law.cell z d a := by
      rw [Fintype.sum_bool]
      unfold fairOutcomeCell
      ring
    simp_rw [hs]
    exact law.normalized

/-- The fine conditioning factors read from the raw table reproduce every
joint cell, including the outcome. -/
theorem fine_outcome_factorization (z : Coarse) (d : Added) (a : Action) (b : Bool) :
    law.coarseMass z * law.addedGiven z d * law.finePropensity z d a * (1 / 2 : ℝ) =
      law.fairOutcomeCell z d a b := by
  unfold addedGiven finePropensity fairOutcomeCell
  field_simp [(law.fineMass_pos z d).ne', (law.coarseMass_pos z).ne']

/-- The coarse factors reproduce the corresponding outcome marginal. -/
theorem coarse_outcome_factorization (z : Coarse) (a : Action) (b : Bool) :
    law.coarseMass z * law.coarsePropensity z a * (1 / 2 : ℝ) =
      ∑ d, law.fairOutcomeCell z d a b := by
  unfold coarsePropensity fairOutcomeCell
  rw [← Finset.sum_div]
  field_simp [(law.coarseMass_pos z).ne']

private def outcome (b : Bool) : ℝ := if b then 1 else 0
private noncomputable def outcomeWeight (_b : Bool) : ℝ := 1 / 2

private theorem outcomeWeight_total : ∑ b, outcomeWeight b = 1 := by
  rw [Fintype.sum_bool]
  norm_num [outcomeWeight]

private theorem outcome_mean : average outcomeWeight outcome = 1 / 2 := by
  unfold average
  rw [Fintype.sum_bool]
  norm_num [outcomeWeight, outcome]

private theorem outcome_variance : average outcomeWeight (fun b => (outcome b - 1 / 2) ^ 2) = 1 / 4 := by
  unfold average
  rw [Fintype.sum_bool]
  norm_num [outcomeWeight, outcome]

/-- Conditional second moment of the actual finite influence function in a
stratum of the independent-outcome table. The influence mean here is zero. -/
noncomputable def influenceSquare (coeff propensity : Action → ℝ) : ℝ :=
  let m : Action → ℝ := fun _ => 1 / 2
  let center := contrast coeff m
  average propensity (fun a => average outcomeWeight (fun b =>
    (influenceAt coeff propensity m (fun _ => outcome) center a b) ^ 2))

omit [Nonempty Action] in
theorem influenceSquare_eq (coeff propensity : Action → ℝ)
    (positive : ∀ a, 0 < propensity a) (total : ∑ a, propensity a = 1) :
    influenceSquare coeff propensity =
      varianceStratum coeff propensity (fun _ => 1 / 2) (fun _ => 1 / 4)
        (contrast coeff (fun _ => 1 / 2)) := by
  exact influence_stratum_square coeff propensity _ _ (fun _ => outcomeWeight) (fun _ => outcome) _
    positive total (fun _ => outcomeWeight_total) (fun _ => outcome_mean) (fun _ => outcome_variance)

omit [Nonempty Added] [Nonempty Action] in
/-- Variance for the coarse adjustment, using its influence function. -/
noncomputable def coarseVariance (coeff : Action → ℝ) : ℝ :=
  average law.coarseMass (fun z => influenceSquare coeff (law.coarsePropensity z))

omit [Nonempty Added] [Nonempty Action] in
/-- Variance for the fine adjustment, using the same underlying law. -/
noncomputable def fineVariance (coeff : Action → ℝ) : ℝ :=
  average law.coarseMass (fun z =>
    average (law.addedGiven z) (fun d => influenceSquare coeff (law.finePropensity z d)))

/-- A varying joint-cell propensity with nonzero contrast weight gives a
strict nested-set variance defeat at this one positive finite law. -/
theorem strict_propensity_defeat (coeff : Action → ℝ)
    (z : Coarse) (d : Added) (a : Action) (weight : coeff a ≠ 0)
    (varies : law.finePropensity z d a ≠ law.coarsePropensity z a) :
    law.coarseVariance coeff < law.fineVariance coeff := by
  let m : Action → ℝ := fun _ => 1 / 2
  let v : Action → ℝ := fun _ => 1 / 4
  let center := contrast coeff m
  have co (u : Coarse) : influenceSquare coeff (law.coarsePropensity u) =
      varianceStratum coeff (law.coarsePropensity u) m v center :=
    influenceSquare_eq coeff _ (law.coarsePropensity_pos u) (law.coarsePropensity_total u)
  have fi (u : Coarse) (j : Added) : influenceSquare coeff (law.finePropensity u j) =
      varianceStratum coeff (law.finePropensity u j) m v center :=
    influenceSquare_eq coeff _ (law.finePropensity_pos u j) (law.finePropensity_total u j)
  have weak (u : Coarse) : influenceSquare coeff (law.coarsePropensity u) ≤
      average (law.addedGiven u) (fun j => influenceSquare coeff (law.finePropensity u j)) := by
    simp only [co u, fi u]
    exact delete_stratum_nonneg coeff _ m v _ _ center (law.addedGiven_total u)
      (fun j => (law.addedGiven_pos u j).le) (law.coarsePropensity_pos u)
      (law.finePropensity_pos u) (law.propensity_tower u) (fun _ => by norm_num [v])
  have strict : influenceSquare coeff (law.coarsePropensity z) <
      average (law.addedGiven z) (fun j => influenceSquare coeff (law.finePropensity z j)) := by
    simp only [co z, fi z]
    exact delete_stratum_strict coeff _ m v _ _ center (law.addedGiven_total z)
      (fun j => (law.addedGiven_pos z j).le) (law.coarsePropensity_pos z)
      (law.finePropensity_pos z) (law.propensity_tower z) (fun _ => by norm_num [v])
      a d weight (by norm_num [v]) (law.addedGiven_pos z d) varies
  unfold coarseVariance fineVariance average
  apply Finset.sum_lt_sum
  · exact fun u _ => mul_le_mul_of_nonneg_left (weak u) (law.coarseMass_pos u).le
  · exact ⟨z, Finset.mem_univ z, mul_lt_mul_of_pos_left strict (law.coarseMass_pos z)⟩

end TreatmentTable

end NPAdjustment.JointPropensity

#print axioms NPAdjustment.JointPropensity.TreatmentTable.fairOutcome_law
#print axioms NPAdjustment.JointPropensity.TreatmentTable.fine_outcome_factorization
#print axioms NPAdjustment.JointPropensity.TreatmentTable.coarse_outcome_factorization
#print axioms NPAdjustment.JointPropensity.TreatmentTable.strict_propensity_defeat
