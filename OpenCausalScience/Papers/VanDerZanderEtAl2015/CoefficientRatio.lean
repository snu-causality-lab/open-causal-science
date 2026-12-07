module
public import OpenCausalScience.Papers.FoygelEtAl2012.InstrumentalVariable

/-! # The conditional instrument ratio

[Van der Zander, Textor and Liśkiewicz (2015)](https://www.ijcai.org/proceedings/2015/457),
IJCAI 2015, §1 and Figure 1(B) ([p. 3243](https://www.ijcai.org/proceedings/2015/0457.pdf#page=1)):
in Figure 1(B), conditioning on `W` gives `Cov(Y, Z | W) / Cov(X, Z | W) = γ`, the coefficient
of the arrow `X → Y`, although `Z` is not an instrument without conditioning.

The partial covariance with `Z` given one covariate `W`,
`Cov(A, Z) - Cov(A, W) Cov(W, Z) / Var(W)`, is linear in `A`. The instrument ratio of
[`FoygelEtAl2012.InstrumentalVariable`](../FoygelEtAl2012/InstrumentalVariable.lean) then
gives the coefficient, provided the partial covariance of the error term `Y - γ X` vanishes and
that of `X` does not. In the linear model of Figure 1(B), both facts are computed from the
structural equations with uncorrelated errors. For a general DAG, condition (b) of
Definition 3.2 is the graphical reason for the first fact; the implication from
d-separation to a vanishing partial covariance is an explicit hypothesis here.
-/

namespace OpenCausalScience.Papers.VanDerZanderEtAl2015.CoefficientRatio

open OpenCausalScience.Papers.FoygelEtAl2012.InstrumentalVariable

@[expose] public section

/-- A covariance that is linear in its first argument. -/
structure LinearCovariance (Ω : Type) where
  cov : (Ω → Rat) → (Ω → Rat) → Rat
  add : ∀ x y w, cov (fun u => x u + y u) w = cov x w + cov y w
  scale : ∀ (a : Rat) x w, cov (fun u => a * x u) w = a * cov x w

/-- The partial covariance with `z` given the covariate `w`, as a linear moment. -/
def partialCovariance {Ω : Type} (C : LinearCovariance Ω) (z w : Ω → Rat) : InstrumentMoment Ω where
  cov x := C.cov x z - C.cov x w * C.cov w z / C.cov w w
  add x y := by
    simp only [C.add]
    grind
  scale a x := by
    simp only [C.scale]
    grind

/-- The coefficient of `X → Y` is the ratio of the partial covariances of `Y` and `X`
with the instrument, if the error term of `Y` has zero partial covariance with it. -/
theorem coefficient_from_partial_covariance {Ω : Type} (C : LinearCovariance Ω)
    (z w x y error : Ω → Rat) (coefficient : Rat)
    (equation : y = fun u => coefficient * x u + error u)
    (blocked : (partialCovariance C z w).cov error = 0)
    (relevant : (partialCovariance C z w).cov x ≠ 0) :
    (partialCovariance C z w).cov y / (partialCovariance C z w).cov x = coefficient :=
  coefficient_from_instrument _ x y error coefficient equation blocked relevant

/-! ## Figure 1(B) -/

/-- Covariance of linear combinations of five uncorrelated error terms with variances `s`.
A variable is the vector of its coefficients on `εW, εZ, εU, εX, εY`. -/
def errorCovariance (s : Fin 5 → Rat) : LinearCovariance (Fin 5) where
  cov a b := a 0 * b 0 * s 0 + a 1 * b 1 * s 1 + a 2 * b 2 * s 2 + a 3 * b 3 * s 3 +
    a 4 * b 4 * s 4
  add x y w := by grind
  scale a x w := by grind

/-- The coefficients of Figure 1(B). -/
structure Figure1Coefficients where
  mu1 : Rat
  mu2 : Rat
  lambda1 : Rat
  lambda2 : Rat
  beta : Rat
  gamma : Rat

namespace Figure1Coefficients

variable (c : Figure1Coefficients)

def unit (k : Fin 5) : Fin 5 → Rat := fun i => if i = k then 1 else 0

def w : Fin 5 → Rat := unit 0
def z : Fin 5 → Rat := fun i => c.mu1 * w i + unit 1 i
def u : Fin 5 → Rat := fun i => c.mu2 * w i + unit 2 i
def x : Fin 5 → Rat := fun i => c.beta * c.z i + c.lambda1 * c.u i + unit 3 i
def y : Fin 5 → Rat := fun i => c.gamma * c.x i + c.lambda2 * c.u i + unit 4 i

/-- The part of `Y` that does not pass through `X → Y`. -/
def error : Fin 5 → Rat := fun i => c.lambda2 * c.u i + unit 4 i

theorem y_equation : c.y = fun i => c.gamma * c.x i + c.error i := by
  funext i
  simp only [y, error]
  grind

theorem partial_error (s : Fin 5 → Rat) (varianceW : s 0 ≠ 0) :
    (partialCovariance (errorCovariance s) c.z w).cov c.error = 0 := by
  simp only [partialCovariance, errorCovariance, error, z, u, w, unit]
  simp
  grind

theorem partial_treatment (s : Fin 5 → Rat) (varianceW : s 0 ≠ 0) :
    (partialCovariance (errorCovariance s) c.z w).cov c.x = c.beta * s 1 := by
  simp only [partialCovariance, errorCovariance, x, z, u, w, unit]
  simp
  grind

/-- Figure 1(B): `Cov(Y, Z | W) / Cov(X, Z | W) = γ` when `β`, `Var(εW)` and `Var(εZ)`
are nonzero. -/
theorem figure1b_ratio (s : Fin 5 → Rat) (varianceW : s 0 ≠ 0) (varianceZ : s 1 ≠ 0)
    (beta : c.beta ≠ 0) :
    (partialCovariance (errorCovariance s) c.z w).cov c.y /
      (partialCovariance (errorCovariance s) c.z w).cov c.x = c.gamma := by
  apply coefficient_from_partial_covariance _ _ _ _ _ c.error _ c.y_equation
    (c.partial_error s varianceW)
  rw [c.partial_treatment s varianceW]
  exact fun h => (Rat.mul_eq_zero.mp h).elim beta varianceZ

/-- Without conditioning, the instrument ratio is `γ + λ₂ μ₂ μ₁ Var(εW) / Cov(X, Z)`. -/
theorem unconditional_ratio (s : Fin 5 → Rat)
    (relevant : (errorCovariance s).cov c.x c.z ≠ 0) :
    (errorCovariance s).cov c.y c.z / (errorCovariance s).cov c.x c.z =
      c.gamma + c.lambda2 * c.mu2 * c.mu1 * s 0 / (errorCovariance s).cov c.x c.z := by
  have expand : (errorCovariance s).cov c.y c.z =
      c.gamma * (errorCovariance s).cov c.x c.z + c.lambda2 * c.mu2 * c.mu1 * s 0 := by
    simp only [errorCovariance, y, x, z, u, w, unit]
    simp
    grind
  rw [expand]
  grind

/-- The coefficients of Figure 1(B), all equal to one. -/
def ones : Figure1Coefficients := ⟨1, 1, 1, 1, 1, 1⟩

/-- With all coefficients and error variances equal to one, `Cov(Y, Z) / Cov(X, Z) = 4 / 3`,
while the ratio of partial covariances given `W` is `γ = 1`. -/
theorem ones_ratios :
    (errorCovariance fun _ => 1).cov ones.y ones.z /
        (errorCovariance fun _ => 1).cov ones.x ones.z = 4 / 3 ∧
      (partialCovariance (errorCovariance fun _ => 1) ones.z w).cov ones.y /
        (partialCovariance (errorCovariance fun _ => 1) ones.z w).cov ones.x = 1 := by
  have hy : (errorCovariance fun _ => 1).cov ones.y ones.z = 4 := by
    simp [errorCovariance, ones, y, x, z, u, w, unit]
    grind
  have hx : (errorCovariance fun _ => 1).cov ones.x ones.z = 3 := by
    simp [errorCovariance, ones, x, z, u, w, unit]
    grind
  exact ⟨by rw [hy, hx], ones.figure1b_ratio _ (by decide) (by decide) (by decide)⟩

end Figure1Coefficients

end

end OpenCausalScience.Papers.VanDerZanderEtAl2015.CoefficientRatio
