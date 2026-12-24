import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CompleteControlledCoordinates
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Ring.Divisibility.Basic

/-! The completed coordinates and their inverse are multivariate
polynomials. Their substitutions induce inverse algebra homomorphisms. -/

namespace CtfLean.CompleteControlledCoordinates

open WorldTerms FiniteExogenous CompleteMomentLabels ControlledCumulantMap
open ControlledTau TriangularCoordinates MvPolynomial
open scoped BigOperators

private noncomputable def polynomialCode {I : Type} : PolynomialExpr ℝ I → MvPolynomial I ℝ
  | .constant c => C c
  | .var i => X i
  | .add p q => polynomialCode p + polynomialCode q
  | .sub p q => polynomialCode p - polynomialCode q
  | .mul p q => polynomialCode p * polynomialCode q

private theorem eval_code {I : Type} (x : I → ℝ) (p : PolynomialExpr ℝ I) :
    eval x (polynomialCode p) = p.eval id x := by
  induction p with
  | constant => simp [polynomialCode, PolynomialExpr.eval]
  | var => simp [polynomialCode, PolynomialExpr.eval]
  | add _ _ h₁ h₂ => simp [polynomialCode, PolynomialExpr.eval, h₁, h₂]
  | sub _ _ h₁ h₂ => simp [polynomialCode, PolynomialExpr.eval, h₁, h₂]
  | mul _ _ h₁ h₂ => simp [polynomialCode, PolynomialExpr.eval, h₁, h₂]

private theorem eval_bind_real {I J : Type*} (x : J → ℝ)
    (f : I → MvPolynomial J ℝ) (p : MvPolynomial I ℝ) :
    eval x (bind₁ f p) = eval (fun i => eval x (f i)) p :=
  aeval_bind₁ x f p

private noncomputable def linearPolynomials {I J : Type*} [Fintype I]
    (L : (I → ℝ) →ₗ[ℝ] (J → ℝ)) (j : J) : MvPolynomial I ℝ := by
  classical
  exact ∑ i, C (L (Pi.single i 1) j) * X i

private theorem eval_linearPolynomials {I J : Type*} [Fintype I]
    (L : (I → ℝ) →ₗ[ℝ] (J → ℝ)) (x : I → ℝ) (j : J) :
    eval x (linearPolynomials L j) = L x j := by
  classical
  have basis_sum : (∑ i, x i • Pi.single i (1 : ℝ)) = x := by
    conv_rhs => rw [← Finset.univ_sum_single x]
    apply Finset.sum_congr rfl
    intro i _
    funext k
    by_cases same : k = i
    · subst k
      simp
    · simp [Pi.single_eq_of_ne same]
  have image := congrArg (fun y => L y j) basis_sum
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at image
  unfold linearPolynomials
  simp only [map_sum, map_mul, eval_C, eval_X]
  rw [← image]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

variable {V : Type} [DecidableEq V] [Fintype V]
variable {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable {admissible : Finset V → Prop}

noncomputable instance thetaKeyFintype (reference : Valuation Value) :
    Fintype (ThetaKey (admissible := admissible) (graph := graph) reference) := by
  classical
  let _ : ∀ v, Fintype (Basis (graph := graph) reference v) := fun _ => by infer_instance
  infer_instance

noncomputable instance controlledKeyFintype (reference : Valuation Value) :
    Fintype (ControlledKey (admissible := admissible) (graph := graph) reference) := by
  classical
  unfold ControlledKey Key Block
  infer_instance

noncomputable instance completeKeyFintype (reference : Valuation Value) :
    Fintype (CompleteKey (admissible := admissible) (graph := graph) reference) :=
  inferInstanceAs (Fintype (ControlledKey reference ⊕ Fin (ResidualDim reference)))

/-- Polynomial of the original cumulants giving one completed joint coordinate. -/
noncomputable def forwardPolynomials (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ)
    (i : CompleteKey (admissible := admissible) (graph := graph) reference) :
    MvPolynomial (ThetaKey (admissible := admissible) (graph := graph) reference) ℝ :=
  bind₁ (linearPolynomials (completeKappa (graph := graph) (admissible := admissible) reference different).toLinearMap)
    (polynomialCode (forwardTerm (completeRank (graph := graph) (admissible := admissible) reference)
      (completeCorrection reference different baseline) i))

/-- Polynomial of the completed joint coordinates giving one original cumulant. -/
noncomputable def inversePolynomials (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ)
    (j : ThetaKey (admissible := admissible) (graph := graph) reference) :
    MvPolynomial (CompleteKey (admissible := admissible) (graph := graph) reference) ℝ :=
  bind₁ (fun i => polynomialCode (inverseTerm (completeRank (graph := graph) (admissible := admissible) reference)
      (completeCorrection reference different baseline) i))
    (linearPolynomials (completeKappa (graph := graph) (admissible := admissible) reference different).symm.toLinearMap j)

theorem eval_forwardPolynomials (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ)
    (x : ThetaKey (admissible := admissible) (graph := graph) reference → ℝ)
    (i : CompleteKey (admissible := admissible) (graph := graph) reference) :
    eval x (forwardPolynomials reference different baseline i) =
      completeTau reference different baseline x i := by
  unfold forwardPolynomials
  simp only [eval_bind_real, eval_linearPolynomials, eval_code]
  rfl

theorem eval_inversePolynomials (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ)
    (x : CompleteKey (admissible := admissible) (graph := graph) reference → ℝ)
    (j : ThetaKey (admissible := admissible) (graph := graph) reference) :
    eval x (inversePolynomials reference different baseline j) =
      (completeTau reference different baseline).symm x j := by
  unfold inversePolynomials
  simp only [eval_bind_real, eval_linearPolynomials, eval_code]
  rfl

noncomputable def completedHomeomorph (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ) :
    (ThetaKey (admissible := admissible) (graph := graph) reference → ℝ) ≃ₜ
      (CompleteKey (admissible := admissible) (graph := graph) reference → ℝ) where
  toEquiv := completeTau reference different baseline
  continuous_toFun := by
    apply continuous_pi
    intro i
    change Continuous (fun x => completeTau reference different baseline x i)
    simpa only [eval_forwardPolynomials] using
      (forwardPolynomials reference different baseline i).continuous_eval
  continuous_invFun := by
    apply continuous_pi
    intro i
    change Continuous (fun x => (completeTau reference different baseline).symm x i)
    simpa only [eval_inversePolynomials] using
      (inversePolynomials reference different baseline i).continuous_eval

/-- Substituting the inverse coordinate polynomials expresses a polynomial
of the original cumulants in the completed joint coordinates. -/
noncomputable def completedPolynomialEquiv (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ) :
    MvPolynomial (ThetaKey (admissible := admissible) (graph := graph) reference) ℝ ≃ₐ[ℝ]
      MvPolynomial (CompleteKey (admissible := admissible) (graph := graph) reference) ℝ := by
  let forward := forwardPolynomials (graph := graph) reference different baseline
  let backward := inversePolynomials (graph := graph) reference different baseline
  refine AlgEquiv.ofAlgHom (bind₁ backward) (bind₁ forward) ?_ ?_
  · ext1 i
    change bind₁ backward (bind₁ forward (X i)) = X i
    rw [bind₁_X_right]
    apply MvPolynomial.funext
    intro x
    simp only [forward, backward, eval_bind_real, eval_forwardPolynomials,
      eval_inversePolynomials, eval_X]
    exact congrFun ((completeTau reference different baseline).apply_symm_apply x) i
  · ext1 i
    change bind₁ forward (bind₁ backward (X i)) = X i
    rw [bind₁_X_right]
    apply MvPolynomial.funext
    intro x
    simp only [forward, backward, eval_bind_real, eval_forwardPolynomials,
      eval_inversePolynomials, eval_X]
    exact congrFun ((completeTau reference different baseline).symm_apply_apply x) i

theorem eval_completedPolynomialEquiv (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ)
    (p : MvPolynomial (ThetaKey (admissible := admissible) (graph := graph) reference) ℝ)
    (x : CompleteKey (admissible := admissible) (graph := graph) reference → ℝ) :
    eval x (completedPolynomialEquiv reference different baseline p) =
      eval ((completeTau reference different baseline).symm x) p := by
  change eval x (bind₁ (inversePolynomials reference different baseline) p) = _
  simp only [eval_bind_real, eval_inversePolynomials]

/-- The coordinate change preserves the coprimality required by the
reduced-ratio criterion. -/
theorem isRelPrime_completedPolynomialEquiv (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ)
    (p q : MvPolynomial (ThetaKey (admissible := admissible) (graph := graph) reference) ℝ) :
    IsRelPrime (completedPolynomialEquiv reference different baseline p)
      (completedPolynomialEquiv reference different baseline q) ↔ IsRelPrime p q := by
  let chart := completedPolynomialEquiv (graph := graph) reference different baseline
  change IsRelPrime (chart p) (chart q) ↔ IsRelPrime p q
  constructor
  · intro coprime d dp dq
    apply (MulEquiv.isUnit_map chart).mp
    exact coprime (map_dvd chart dp) (map_dvd chart dq)
  · intro coprime d dp dq
    obtain ⟨z, rfl⟩ := chart.surjective d
    exact (MulEquiv.isUnit_map chart).mpr
      (coprime ((map_dvd_iff chart).mp dp) ((map_dvd_iff chart).mp dq))

#print axioms eval_forwardPolynomials
#print axioms eval_inversePolynomials
#print axioms completedHomeomorph
#print axioms completedPolynomialEquiv
#print axioms eval_completedPolynomialEquiv
#print axioms isRelPrime_completedPolynomialEquiv

end CtfLean.CompleteControlledCoordinates
