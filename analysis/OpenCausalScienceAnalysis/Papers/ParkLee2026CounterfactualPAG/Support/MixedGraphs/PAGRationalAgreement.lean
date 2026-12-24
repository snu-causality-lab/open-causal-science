import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.OpenRatio
import Mathlib.Tactic.FieldSimp

/-! Rational observational expressions and equality transfer through a
polynomial reconstruction of the positive nested model. -/

namespace CtfLean.PAGRationalAgreement

open MvPolynomial

universe u v

inductive Expression (Cell : Type u)
  | constant (value : ℝ)
  | cell (index : Cell)
  | add (left right : Expression Cell)
  | multiply (left right : Expression Cell)
  | divide (numerator denominator : Expression Cell)

variable {Cell : Type u} {Coordinate : Type v}

noncomputable def evaluate (observation : Cell → ℝ) : Expression Cell → ℝ
  | .constant value => value
  | .cell index => observation index
  | .add left right => evaluate observation left + evaluate observation right
  | .multiply left right => evaluate observation left * evaluate observation right
  | .divide left right => evaluate observation left / evaluate observation right

/-- Every division in the expression must have a nonzero denominator. -/
def Defined (observation : Cell → ℝ) : Expression Cell → Prop
  | .constant _ | .cell _ => True
  | .add left right | .multiply left right => Defined observation left ∧ Defined observation right
  | .divide left right =>
    Defined observation left ∧ Defined observation right ∧ evaluate observation right ≠ 0

abbrev Polynomial (Coordinate : Type v) := MvPolynomial Coordinate ℝ

abbrev Reconstruction (Cell : Type u) (Coordinate : Type v) := Cell → Polynomial Coordinate

noncomputable def reconstruct (chart : Reconstruction Cell Coordinate) (point : Coordinate → ℝ) :
    Cell → ℝ :=
  fun index => eval point (chart index)

private noncomputable def fraction (chart : Reconstruction Cell Coordinate) :
    Expression Cell → Polynomial Coordinate × Polynomial Coordinate
  | .constant value => (C value, 1)
  | .cell index => (chart index, 1)
  | .add left right =>
    let (a, b) := fraction chart left
    let (c, d) := fraction chart right
    (a * d + b * c, b * d)
  | .multiply left right =>
    let (a, b) := fraction chart left
    let (c, d) := fraction chart right
    (a * c, b * d)
  | .divide left right =>
    let (a, b) := fraction chart left
    let (c, d) := fraction chart right
    (a * d, b * c)

private theorem fraction_spec (chart : Reconstruction Cell Coordinate) (point : Coordinate → ℝ)
    (expression : Expression Cell) (defined : Defined (reconstruct chart point) expression) :
    let (numerator, denominator) := fraction chart expression
    eval point denominator ≠ 0 ∧
      evaluate (reconstruct chart point) expression = eval point numerator / eval point denominator := by
  induction expression with
  | constant => simp [fraction, evaluate]
  | cell => simp [fraction, evaluate, reconstruct]
  | add left right leftIH rightIH =>
    obtain ⟨hLeft, eqLeft⟩ := leftIH defined.1
    obtain ⟨hRight, eqRight⟩ := rightIH defined.2
    simp only [fraction, evaluate, map_mul, map_add]
    exact ⟨mul_ne_zero hLeft hRight, by rw [eqLeft, eqRight, div_add_div _ _ hLeft hRight]⟩
  | multiply left right leftIH rightIH =>
    obtain ⟨hLeft, eqLeft⟩ := leftIH defined.1
    obtain ⟨hRight, eqRight⟩ := rightIH defined.2
    simp only [fraction, evaluate, map_mul]
    exact ⟨mul_ne_zero hLeft hRight, by rw [eqLeft, eqRight, mul_div_mul_comm]⟩
  | divide left right leftIH rightIH =>
    obtain ⟨hLeft, eqLeft⟩ := leftIH defined.1
    obtain ⟨hRight, eqRight⟩ := rightIH defined.2.1
    have nonzero : eval point (fraction chart right).1 ≠ 0 := by
      have given := defined.2.2
      rw [eqRight] at given
      intro zero
      exact given (by simp [zero])
    simp only [fraction, evaluate, map_mul]
    refine ⟨mul_ne_zero hLeft nonzero, ?_⟩
    rw [eqLeft, eqRight]
    field_simp [hLeft, hRight, nonzero]

/-- Two defined rational expressions that agree on an open parameter
region agree at every reconstructed input where both are defined. -/
theorem equal_on_chart_of_equal_on_open [Finite Coordinate]
    (chart : Reconstruction Cell Coordinate) (left right : Expression Cell)
    (region : Set (Coordinate → ℝ)) (nonempty : region.Nonempty) (openRegion : IsOpen region)
    (localEquality : ∀ point ∈ region,
      let observed := reconstruct chart point
      Defined observed left ∧ Defined observed right ∧ evaluate observed left = evaluate observed right)
    (point : Coordinate → ℝ)
    (leftDefined : Defined (reconstruct chart point) left)
    (rightDefined : Defined (reconstruct chart point) right) :
    evaluate (reconstruct chart point) left = evaluate (reconstruct chart point) right := by
  let l := fraction chart left
  let r := fraction chart right
  have identity : l.1 * r.2 = r.1 * l.2 := by
    apply OpenRatio.polynomials_eq_of_eval_eq_on_open nonempty openRegion
    intro x hx
    obtain ⟨definedLeft, definedRight, equal⟩ := localEquality x hx
    obtain ⟨leftDenom, leftValue⟩ := fraction_spec chart x left definedLeft
    obtain ⟨rightDenom, rightValue⟩ := fraction_spec chart x right definedRight
    rw [leftValue, rightValue] at equal
    simpa only [map_mul] using (div_eq_div_iff leftDenom rightDenom).mp equal
  obtain ⟨leftDenom, leftValue⟩ := fraction_spec chart point left leftDefined
  obtain ⟨rightDenom, rightValue⟩ := fraction_spec chart point right rightDefined
  rw [leftValue, rightValue]
  apply (div_eq_div_iff leftDenom rightDenom).mpr
  simpa only [map_mul] using congrArg (eval point) identity

/-- The rational transfer used in the PAG agreement proof. The premises
state polynomial reconstruction of every positive nested input and
realization of some open reconstructed neighborhood by actual SCM inputs. -/
theorem observational_rational_equality [Finite Coordinate]
    (chart : Reconstruction Cell Coordinate)
    (positiveNested actualNearUniform : (Cell → ℝ) → Prop)
    (covers : ∀ observed, positiveNested observed → ∃ point, reconstruct chart point = observed)
    (region : Set (Coordinate → ℝ)) (nonempty : region.Nonempty) (openRegion : IsOpen region)
    (realized : ∀ point ∈ region,
      positiveNested (reconstruct chart point) ∧ actualNearUniform (reconstruct chart point))
    (left right : Expression Cell)
    (defined : ∀ observed, positiveNested observed → Defined observed left ∧ Defined observed right)
    (onActual : ∀ observed, actualNearUniform observed → evaluate observed left = evaluate observed right)
    (observed : Cell → ℝ) (positive : positiveNested observed) :
    evaluate observed left = evaluate observed right := by
  obtain ⟨point, rfl⟩ := covers observed positive
  obtain ⟨leftDefined, rightDefined⟩ := defined _ positive
  refine equal_on_chart_of_equal_on_open chart left right region nonempty openRegion ?_ point
    leftDefined rightDefined
  intro coordinate inRegion
  obtain ⟨source, actual⟩ := realized coordinate inRegion
  exact ⟨(defined _ source).1, (defined _ source).2, onActual _ actual⟩

/-- Transfer the target chart's reconstruction equalities to all positive
source inputs, using only actual SCM realizations on the open neighborhood. -/
theorem observational_nested_containment [Finite Coordinate] {Constraint : Type*}
    (chart : Reconstruction Cell Coordinate)
    (sourceNested targetNested actualNearUniform : (Cell → ℝ) → Prop)
    (covers : ∀ observed, sourceNested observed → ∃ point, reconstruct chart point = observed)
    (region : Set (Coordinate → ℝ)) (nonempty : region.Nonempty) (openRegion : IsOpen region)
    (realized : ∀ point ∈ region,
      sourceNested (reconstruct chart point) ∧ actualNearUniform (reconstruct chart point))
    (left right : Constraint → Expression Cell)
    (defined : ∀ observed, sourceNested observed →
      ∀ index, Defined observed (left index) ∧ Defined observed (right index))
    (targetCriterion : ∀ observed, sourceNested observed → (targetNested observed ↔
      ∀ index, evaluate observed (left index) = evaluate observed (right index)))
    (actualBelongs : ∀ observed, actualNearUniform observed → targetNested observed)
    (observed : Cell → ℝ) (positive : sourceNested observed) :
    targetNested observed := by
  apply (targetCriterion observed positive).mpr
  intro index
  apply observational_rational_equality chart sourceNested
    (fun input => sourceNested input ∧ actualNearUniform input)
    covers region nonempty openRegion ?_ (left index) (right index)
    (fun input present => defined input present index) ?_ observed positive
  · intro point present
    obtain ⟨source, actual⟩ := realized point present
    exact ⟨source, source, actual⟩
  · rintro input ⟨source, actual⟩
    exact (targetCriterion input source).mp (actualBelongs input actual) index

/-- Successful formulas of two diagrams agree on the shared positive
nested model once a common SCM realizes the local reconstructed inputs
with the same source and query values in both diagrams. -/
theorem agreement_from_shared_realization [Finite Coordinate] {First Second : Type*}
    (chart : Reconstruction Cell Coordinate) (positiveNested : (Cell → ℝ) → Prop)
    (covers : ∀ observed, positiveNested observed → ∃ point, reconstruct chart point = observed)
    (region : Set (Coordinate → ℝ)) (nonempty : region.Nonempty) (openRegion : IsOpen region)
    (firstObservation : First → Cell → ℝ) (secondObservation : Second → Cell → ℝ)
    (firstQuery : First → ℝ) (secondQuery : Second → ℝ)
    (left right : Expression Cell)
    (defined : ∀ observed, positiveNested observed → Defined observed left ∧ Defined observed right)
    (leftSound : ∀ model, evaluate (firstObservation model) left = firstQuery model)
    (rightSound : ∀ model, evaluate (secondObservation model) right = secondQuery model)
    (shared : ∀ point ∈ region, positiveNested (reconstruct chart point) ∧
      ∃ first second, firstObservation first = reconstruct chart point ∧
        secondObservation second = reconstruct chart point ∧ firstQuery first = secondQuery second)
    (observed : Cell → ℝ) (positive : positiveNested observed) :
    evaluate observed left = evaluate observed right := by
  obtain ⟨point, rfl⟩ := covers observed positive
  have atInput := defined _ positive
  apply equal_on_chart_of_equal_on_open chart left right region nonempty openRegion ?_ point atInput.1 atInput.2
  intro coordinate present
  obtain ⟨source, first, second, firstEq, secondEq, sameQuery⟩ := shared coordinate present
  refine ⟨(defined _ source).1, (defined _ source).2, ?_⟩
  calc
    evaluate (reconstruct chart coordinate) left = evaluate (firstObservation first) left :=
      congrArg (evaluate · left) firstEq.symm
    _ = firstQuery first := leftSound first
    _ = secondQuery second := sameQuery
    _ = evaluate (secondObservation second) right := (rightSound second).symm
    _ = evaluate (reconstruct chart coordinate) right := congrArg (evaluate · right) secondEq

#print axioms observational_rational_equality
#print axioms observational_nested_containment
#print axioms agreement_from_shared_realization

end CtfLean.PAGRationalAgreement
