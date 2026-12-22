import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Exact finite adjustment scores and their variances. -/

namespace NPAdjustment.JointFiniteProxy

open scoped BigOperators

variable {Ω Action Stratum : Type*} [Fintype Ω] [Fintype Action]
  [DecidableEq Action] [DecidableEq Stratum]

noncomputable def cellMass (mass : Ω → ℝ) (act : Ω → Action) (z : Ω → Stratum)
    (a : Action) (s : Stratum) : ℝ :=
  ∑ u, if act u = a ∧ z u = s then mass u else 0

noncomputable def propensity (mass : Ω → ℝ) (act : Ω → Action) (z : Ω → Stratum)
    (a : Action) (s : Stratum) : ℝ :=
  cellMass mass act z a s / ∑ u, if z u = s then mass u else 0

noncomputable def regression (mass : Ω → ℝ) (act : Ω → Action) (z : Ω → Stratum)
    (y : Ω → ℝ) (a : Action) (s : Stratum) : ℝ :=
  (∑ u, if act u = a ∧ z u = s then mass u * y u else 0) / cellMass mass act z a s

noncomputable def meanFromRegression (mass : Ω → ℝ) (act : Ω → Action) (z : Ω → Stratum)
    (y : Ω → ℝ) (a : Action) : ℝ :=
  ∑ u, mass u * regression mass act z y a (z u)

noncomputable def adjustmentScore (mass : Ω → ℝ) (act : Ω → Action) (z : Ω → Stratum)
    (coeff : Action → ℝ) (y : Ω → ℝ) (u : Ω) : ℝ :=
  ∑ a, coeff a * ((if act u = a then
    (y u - regression mass act z y a (z u)) / propensity mass act z a (z u) else 0) +
    regression mass act z y a (z u) - meanFromRegression mass act z y a)

noncomputable def adjustmentVariance (mass : Ω → ℝ) (act : Ω → Action) (z : Ω → Stratum)
    (coeff : Action → ℝ) (y : Ω → ℝ) : ℝ :=
  let score := adjustmentScore mass act z coeff y
  (∑ u, mass u * score u ^ 2) - (∑ u, mass u * score u) ^ 2

end NPAdjustment.JointFiniteProxy
