import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ControlledTau
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod

/-! Complete controlled cumulants by coordinates in the kernel of their
linear map, and extend the triangular change to joint cells by the identity
on those additional coordinates. -/

namespace CtfLean.CompleteControlledCoordinates

open WorldTerms FiniteExogenous CompleteMomentLabels ControlledCumulantMap
open ControlledTau TriangularCoordinates
open scoped BigOperators

section Split

variable {R X Y : Type*} [Ring R] [AddCommGroup X] [AddCommGroup Y]
variable [Module R X] [Module R Y]

/-- The component left after subtracting the lifted observed coordinates. -/
def kernelComponent (F : X →ₗ[R] Y) (G : Y →ₗ[R] X)
    (right : F.comp G = LinearMap.id) : X →ₗ[R] F.ker :=
  LinearMap.codRestrict F.ker (LinearMap.id - G.comp F) fun x => by
    apply LinearMap.mem_ker.mpr
    change F (x - G (F x)) = 0
    rw [map_sub]
    have h : F (G (F x)) = F x := LinearMap.congr_fun right (F x)
    rw [h, sub_self]

/-- A linear right inverse gives coordinates consisting of the image and
the kernel residual. -/
def splitLinear (F : X →ₗ[R] Y) (G : Y →ₗ[R] X)
    (right : F.comp G = LinearMap.id) : X ≃ₗ[R] Y × F.ker := by
  refine LinearEquiv.ofLinearMap (F.prod (kernelComponent F G right))
    (G.coprod F.ker.subtype) ?_ ?_
  · apply LinearMap.ext
    rintro ⟨y, residual⟩
    have lift : F (G y) = y := LinearMap.congr_fun right y
    have killed : F residual.val = 0 := LinearMap.mem_ker.mp residual.property
    have recovered : F (G y + residual.val) = y := by rw [map_add, lift, killed, add_zero]
    apply Prod.ext
    · exact recovered
    · apply Subtype.ext
      change G y + residual.val - G (F (G y + residual.val)) = residual.val
      rw [recovered, add_comm (G y), add_sub_cancel_right]
  · apply LinearMap.ext
    intro x
    change G (F x) + (x - G (F x)) = x
    rw [add_comm, sub_add_cancel]

end Split

variable {V : Type} [DecidableEq V] [Fintype V]
variable {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable {admissible : Finset V → Prop}

abbrev ThetaKey (reference : Valuation Value) :=
  Label admissible (Basis (graph := graph) reference)

abbrev ControlledKey (reference : Valuation Value) :=
  Key (admissible := admissible) (graph := graph) reference

noncomputable def controlledLinear (reference : Valuation Value) :
    (ThetaKey (admissible := admissible) (graph := graph) reference → ℝ) →ₗ[ℝ]
      (ControlledKey (admissible := admissible) (graph := graph) reference → ℝ) where
  toFun theta i := coordinateMap reference theta i.1 i.2
  map_add' x y := by
    funext i
    exact congrFun (congrFun (coordinateMap_add reference x y) i.1) i.2
  map_smul' scalar x := by
    funext i
    exact congrFun (congrFun (coordinateMap_smul reference scalar x) i.1) i.2

noncomputable def controlledSection (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a) :
    (ControlledKey (admissible := admissible) (graph := graph) reference → ℝ) →ₗ[ℝ]
      (ThetaKey (admissible := admissible) (graph := graph) reference → ℝ) where
  toFun kappa := coordinateLift reference different (fun B a => kappa ⟨B, a⟩)
  map_add' _ _ := by
    classical
    funext label
    simp only [coordinateLift, blockLift, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    classical
    funext label
    simp only [coordinateLift, blockLift, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_assoc, Finset.mul_sum]

theorem controlledSection_right (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a) :
    (controlledLinear (admissible := admissible) (graph := graph) reference).comp
      (controlledSection reference different) = LinearMap.id := by
  apply LinearMap.ext
  intro coords
  funext i
  exact congrFun (congrFun
    (coordinateMap_coordinateLift reference different (fun B a => coords ⟨B, a⟩)) i.1) i.2

noncomputable abbrev ResidualDim (reference : Valuation Value) : Nat :=
  Module.finrank ℝ ((controlledLinear (admissible := admissible) (graph := graph) reference).ker)

abbrev CompleteKey (reference : Valuation Value) :=
  ControlledKey (admissible := admissible) (graph := graph) reference ⊕
    Fin (ResidualDim (admissible := admissible) (graph := graph) reference)

/-- The choice of a finite basis indexes all directions unseen by the
complete interventional kernels. -/
noncomputable def residualBasis (reference : Valuation Value) :
    Module.Basis (Fin (ResidualDim (admissible := admissible) (graph := graph) reference)) ℝ
      ((controlledLinear (admissible := admissible) (graph := graph) reference).ker) := by
  classical
  let _ : ∀ v, Fintype (Basis (graph := graph) reference v) := fun _ => by infer_instance
  exact Module.finBasis ℝ _

noncomputable def completeKappa (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a) :
    (ThetaKey (admissible := admissible) (graph := graph) reference → ℝ) ≃ₗ[ℝ]
      (CompleteKey (admissible := admissible) (graph := graph) reference → ℝ) :=
  (splitLinear (controlledLinear reference) (controlledSection reference different)
      (controlledSection_right reference different)).trans
    (((LinearEquiv.refl ℝ _).prodCongr (residualBasis reference).equivFun).trans
      (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm)

theorem completeKappa_inl (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (theta : ThetaKey (admissible := admissible) (graph := graph) reference → ℝ)
    (i : ControlledKey (admissible := admissible) (graph := graph) reference) :
    completeKappa reference different theta (Sum.inl i) =
      coordinateMap reference theta i.1 i.2 := rfl

theorem completeKappa_inr (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (theta : ThetaKey (admissible := admissible) (graph := graph) reference → ℝ)
    (i : Fin (ResidualDim (admissible := admissible) (graph := graph) reference)) :
    completeKappa reference different theta (Sum.inr i) =
      (residualBasis reference).equivFun
        (kernelComponent (controlledLinear reference) (controlledSection reference different)
          (controlledSection_right reference different) theta) i := rfl

def completeRank (reference : Valuation Value) :
    CompleteKey (admissible := admissible) (graph := graph) reference → Nat
  | Sum.inl i => rank reference i
  | Sum.inr _ => 0

/-- Extend the checked lower-block correction by zero on the kernel coordinates. -/
noncomputable def completeCorrection (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ) :
    Corrections ℝ (completeRank (admissible := admissible) (graph := graph) reference)
  | Sum.inl i => (correction reference different baseline i).subst
      (fun lower => .var ⟨Sum.inl lower.val, lower.property⟩)
  | Sum.inr _ => .constant 0

theorem completeForward_inl (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ)
    (x : CompleteKey (admissible := admissible) (graph := graph) reference → ℝ)
    (i : ControlledKey (admissible := admissible) (graph := graph) reference) :
    forward id (completeRank reference) (completeCorrection reference different baseline) x (Sum.inl i) =
      forward id (rank reference) (correction reference different baseline) (fun j => x (Sum.inl j)) i := by
  rw [forward_at, forward_at]
  simp only [completeCorrection, PolynomialExpr.eval_subst, PolynomialExpr.eval]

theorem completeForward_inr (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ)
    (x : CompleteKey (admissible := admissible) (graph := graph) reference → ℝ)
    (i : Fin (ResidualDim (admissible := admissible) (graph := graph) reference)) :
    forward id (completeRank reference) (completeCorrection reference different baseline) x (Sum.inr i) =
      x (Sum.inr i) := by
  rw [forward_at]
  simp only [completeCorrection, PolynomialExpr.eval, id_eq, add_zero]

/-- Complete joint coordinates: the same kernel residual accompanies the
joint-cell coordinates. The inverse reverses the triangular transformation
and then the linear split. -/
noncomputable def completeTau (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ) :
    (ThetaKey (admissible := admissible) (graph := graph) reference → ℝ) ≃
      (CompleteKey (admissible := admissible) (graph := graph) reference → ℝ) :=
  (completeKappa reference different).toEquiv.trans
    (homeomorph id (completeRank reference) (completeCorrection reference different baseline)).toEquiv

theorem completeTau_inl (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ) (nonempty : ∀ B : Block admissible, B.val.Nonempty)
    (theta : ThetaKey (admissible := admissible) (graph := graph) reference → ℝ)
    (i : ControlledKey (admissible := admissible) (graph := graph) reference) :
    completeTau reference different baseline theta (Sum.inl i) =
      jointCoordinate reference different baseline theta i := by
  change forward id (completeRank reference) (completeCorrection reference different baseline)
    (completeKappa reference different theta) (Sum.inl i) = _
  rw [completeForward_inl]
  have equal : (fun j => completeKappa reference different theta (Sum.inl j)) =
      (fun j : ControlledKey (admissible := admissible) (graph := graph) reference =>
        coordinateMap reference theta j.1 j.2) := funext (completeKappa_inl reference different theta)
  rw [equal]
  exact (congrFun (rowMoment_eq_triangular reference different baseline nonempty _) i).symm

theorem completeTau_inr (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (baseline : Block admissible → ℝ)
    (theta : ThetaKey (admissible := admissible) (graph := graph) reference → ℝ)
    (i : Fin (ResidualDim (admissible := admissible) (graph := graph) reference)) :
    completeTau reference different baseline theta (Sum.inr i) =
      completeKappa reference different theta (Sum.inr i) := by
  exact completeForward_inr reference different baseline _ i

#print axioms splitLinear
#print axioms completeKappa
#print axioms completeTau_inl
#print axioms completeTau_inr

end CtfLean.CompleteControlledCoordinates
