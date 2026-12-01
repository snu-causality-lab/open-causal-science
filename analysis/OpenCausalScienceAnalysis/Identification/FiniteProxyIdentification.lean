module
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Miao, Geng and Tchetgen Tchetgen (Biometrika, 2018), Section 2, Eq. (5).
https://doi.org/10.1093/biomet/asy038
Finite equally sized supports for the two proxies and the latent confounder.
The assumptions give separate marginal factorizations for `W` and `Y`.
-/

namespace OpenCausalScienceAnalysis.Identification.FiniteProxyIdentification

open scoped BigOperators

@[expose] public section

variable {X Y : Type*} {k : ℕ}

/-- The observed marginal cells needed by Eq. (5). -/
structure ObservedLaw (X Y : Type*) (k : ℕ) where
  proxyJoint : Fin k → X → Fin k → ℚ
  outcomeJoint : Y → X → Fin k → ℚ
  treatmentProxyJoint : X → Fin k → ℚ
  proxyMarginal : Fin k → ℚ

/-- The latent and conditional cells for the two marginal factorizations.
The outcome and proxy kernels express `Z ⟂ Y | (U,X)` and `W ⟂ (Z,X) | U`, respectively. -/
structure Model (X Y : Type*) (k : ℕ) [Fintype X] [Fintype Y] where
  latentJoint : Fin k → X → Fin k → ℚ
  proxyKernel : Matrix (Fin k) (Fin k) ℚ
  outcomeKernel : Y → X → Fin k → ℚ
  latent_nonnegative : ∀ u x z, 0 ≤ latentJoint u x z
  latent_total : ∑ u, ∑ x, ∑ z, latentJoint u x z = 1
  proxy_nonnegative : ∀ w u, 0 ≤ proxyKernel w u
  proxy_total : ∀ u, ∑ w, proxyKernel w u = 1
  outcome_nonnegative : ∀ y x u, 0 ≤ outcomeKernel y x u
  outcome_total : ∀ x u, ∑ y, outcomeKernel y x u = 1

variable [Fintype X] [Fintype Y]

/-- The marginal probability of the latent confounder. -/
def Model.latentMarginal (m : Model X Y k) (u : Fin k) : ℚ :=
  ∑ x, ∑ z, m.latentJoint u x z

/-- Joint observed masses obtained by summing over the unobserved confounder. -/
def Model.observe (m : Model X Y k) : ObservedLaw X Y k where
  proxyJoint w x z := ∑ u, m.proxyKernel w u * m.latentJoint u x z
  outcomeJoint y x z := ∑ u, m.outcomeKernel y x u * m.latentJoint u x z
  treatmentProxyJoint x z := ∑ u, m.latentJoint u x z
  proxyMarginal w := ∑ u, m.proxyKernel w u * m.latentMarginal u

/-- `P(U | Z,x)` with columns indexed by `z`. -/
def Model.latentConditional (m : Model X Y k) (x : X) : Matrix (Fin k) (Fin k) ℚ :=
  fun u z => m.latentJoint u x z / m.observe.treatmentProxyJoint x z

/-- `P(W | Z,x)` with columns indexed by `z`. -/
def ObservedLaw.proxyConditional (obs : ObservedLaw X Y k) (x : X) :
    Matrix (Fin k) (Fin k) ℚ :=
  fun w z => obs.proxyJoint w x z / obs.treatmentProxyJoint x z

/-- `P(y | Z,x)` as a row vector. -/
def ObservedLaw.outcomeConditional (obs : ObservedLaw X Y k) (x : X) (y : Y) :
    Matrix (Fin 1) (Fin k) ℚ :=
  fun _ z => obs.outcomeJoint y x z / obs.treatmentProxyJoint x z

/-- `P(y | U,x)` as a row vector. -/
def Model.outcomeRow (m : Model X Y k) (x : X) (y : Y) : Matrix (Fin 1) (Fin k) ℚ :=
  fun _ u => m.outcomeKernel y x u

/-- The latent-standardization target `∑ u, P(y | u,x) P(u)` on the left of Eq. (5). -/
def Model.interventionalMass (m : Model X Y k) (x : X) (y : Y) : ℚ :=
  ∑ u, m.outcomeKernel y x u * m.latentMarginal u

/-- `P(W)` as a column vector. -/
def ObservedLaw.proxyColumn (obs : ObservedLaw X Y k) : Matrix (Fin k) (Fin 1) ℚ :=
  fun w _ => obs.proxyMarginal w

/-- The observable right side of Eq. (5). -/
noncomputable def ObservedLaw.recoveredMass (obs : ObservedLaw X Y k) (x : X) (y : Y) : ℚ :=
  (obs.outcomeConditional x y * (obs.proxyConditional x)⁻¹ * obs.proxyColumn) 0 0

/-- Equation (1) follows by marginalization and observed conditioning. -/
theorem proxy_conditional_factorization (m : Model X Y k) (x : X)
    (positive : ∀ z, 0 < m.observe.treatmentProxyJoint x z) :
    m.observe.proxyConditional x = m.proxyKernel * m.latentConditional x := by
  ext w z
  simp only [ObservedLaw.proxyConditional, Matrix.mul_apply]
  apply (div_eq_iff (ne_of_gt (positive z))).2
  simp only [Finset.sum_mul, Model.latentConditional, mul_assoc,
    div_mul_cancel₀ _ (ne_of_gt (positive z))]
  rfl

/-- Equation (2) follows by marginalization and observed conditioning. -/
theorem outcome_conditional_factorization (m : Model X Y k) (x : X) (y : Y)
    (positive : ∀ z, 0 < m.observe.treatmentProxyJoint x z) :
    m.observe.outcomeConditional x y = m.outcomeRow x y * m.latentConditional x := by
  ext i z
  simp only [ObservedLaw.outcomeConditional, Matrix.mul_apply]
  apply (div_eq_iff (ne_of_gt (positive z))).2
  simp only [Finset.sum_mul, Model.latentConditional, mul_assoc,
    div_mul_cancel₀ _ (ne_of_gt (positive z))]
  rfl

/-- Equation (5) under positivity of the conditioning events and the observed
square matrix rank condition. The latent kernel is absent from the recovered value. -/
theorem interventional_mass_eq_observed (m : Model X Y k) (x : X) (y : Y)
    (positive : ∀ z, 0 < m.observe.treatmentProxyJoint x z)
    (rank : (m.observe.proxyConditional x).det ≠ 0) :
    m.interventionalMass x y = m.observe.recoveredMass x y := by
  let A := m.observe.proxyConditional x
  let K := m.proxyKernel
  let Q := m.latentConditional x
  let p : Matrix (Fin k) (Fin 1) ℚ := fun u _ => m.latentMarginal u
  have hp : m.observe.proxyColumn = K * p := by
    ext w i
    rw [Matrix.mul_apply]
    rfl
  have hf : A = K * Q := proxy_conditional_factorization m x positive
  have hQ : IsUnit Q.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    apply rank
    change A.det = 0
    rw [hf, Matrix.det_mul, hz, mul_zero]
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr rank
  have hcancel : Q * A⁻¹ * K = 1 := by
    calc
      _ = Q * A⁻¹ * K * (Q * Q⁻¹) := by rw [Matrix.mul_nonsing_inv Q hQ, mul_one]
      _ = Q * (A⁻¹ * (K * Q)) * Q⁻¹ := by simp only [mul_assoc]
      _ = 1 := by
        rw [← hf, Matrix.nonsing_inv_mul A hA, mul_one, Matrix.mul_nonsing_inv Q hQ]
  symm
  calc
    m.observe.recoveredMass x y =
        (m.outcomeRow x y * ((Q * A⁻¹ * K) * p)) 0 0 := by
      unfold ObservedLaw.recoveredMass
      rw [hp, outcome_conditional_factorization m x y positive]
      change (m.outcomeRow x y * Q * A⁻¹ * (K * p)) 0 0 = _
      simp only [Matrix.mul_assoc]
    _ = m.interventionalMass x y := by
      rw [hcancel, Matrix.one_mul]
      rfl

/-- The intervention mass agrees in any two latent models with the same observed law. -/
theorem same_observed_eq_interventional_mass (first second : Model X Y k) (x : X) (y : Y)
    (same : first.observe = second.observe)
    (positive : ∀ z, 0 < first.observe.treatmentProxyJoint x z)
    (rank : (first.observe.proxyConditional x).det ≠ 0) :
    first.interventionalMass x y = second.interventionalMass x y := by
  have otherPositive : ∀ z, 0 < second.observe.treatmentProxyJoint x z := same ▸ positive
  have otherRank : (second.observe.proxyConditional x).det ≠ 0 := same ▸ rank
  rw [interventional_mass_eq_observed first x y positive rank,
    interventional_mass_eq_observed second x y otherPositive otherRank, same]

namespace BinaryIllustration

/-- Binary confounder with uniform marginal. Treatment and both proxies each
match the confounder with probability `3/4`. The two outcome kernels depend on
both treatment and the confounder. -/
def model : Model (Fin 2) (Fin 2) 2 where
  latentJoint u x z := (1/2) * (if x = u then 3/4 else 1/4) * (if z = u then 3/4 else 1/4)
  proxyKernel := fun w u => if w = u then 3/4 else 1/4
  outcomeKernel y x u :=
    let p : ℚ := if x = 0 then (if u = 0 then 1/5 else 2/5) else (if u = 0 then 3/5 else 4/5)
    if y = 1 then p else 1 - p
  latent_nonnegative := by
    intro u x z
    fin_cases u <;> fin_cases x <;> fin_cases z <;> norm_num
  latent_total := by norm_num [Fin.sum_univ_two]
  proxy_nonnegative := by
    intro w u
    fin_cases w <;> fin_cases u <;> norm_num
  proxy_total := by
    intro u
    fin_cases u <;> norm_num [Fin.sum_univ_two]
  outcome_nonnegative := by
    intro y x u
    fin_cases y <;> fin_cases x <;> fin_cases u <;> norm_num
  outcome_total := by
    intro x u
    fin_cases x <;> fin_cases u <;> norm_num [Fin.sum_univ_two]

/-- Every observed conditioning event has positive mass. -/
theorem positive (x z : Fin 2) : 0 < model.observe.treatmentProxyJoint x z := by
  fin_cases x <;> fin_cases z <;> norm_num [Model.observe, model, Fin.sum_univ_two]

/-- The observed proxy matrix is invertible within each treatment arm. -/
theorem proxy_determinant (x : Fin 2) : (model.observe.proxyConditional x).det = 1/5 := by
  fin_cases x <;> norm_num [Matrix.det_fin_two, ObservedLaw.proxyConditional, Model.observe,
    model, Fin.sum_univ_two]

/-- Identification recovers outcome probabilities `3/10` and `7/10`. -/
theorem recovered_outcome_masses :
    model.observe.recoveredMass 0 1 = 3/10 ∧ model.observe.recoveredMass 1 1 = 7/10 := by
  have recover (x : Fin 2) := interventional_mass_eq_observed model x 1 (positive x) (by
    rw [proxy_determinant x]
    norm_num)
  rw [← recover 0, ← recover 1]
  norm_num [Model.interventionalMass, Model.latentMarginal, model, Fin.sum_univ_two]

end BinaryIllustration

end
end OpenCausalScienceAnalysis.Identification.FiniteProxyIdentification
