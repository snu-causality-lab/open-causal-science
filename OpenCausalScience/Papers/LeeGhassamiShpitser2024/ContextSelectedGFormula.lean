module
public import OpenCausalScience.Probability.FiniteSummation

/-! # Context-selected g-formula with parent support

Lee, Ghassami and Shpitser (UAI 2024), Theorem 2 and Eq. (2).
The finite kernel substitution below uses positive support at each required
parent assignment, in addition to the context that leaves the mechanism unchanged.

Source: https://proceedings.mlr.press/v244/lee24b.html
-/

namespace OpenCausalScience.Papers.LeeGhassamiShpitser2024.ContextSelectedGFormula

open Probability.FiniteSummation

@[expose] public section

variable {V C Row : Type}

/-- Check the marginal laidback coverage condition from Theorem 2. -/
def hasLaidbackCoverage (vertices : List V) (contexts : List C)
    (laidback : V → C → Bool) : Bool :=
  vertices.all fun v => contexts.any (laidback v)

theorem has_laidback_coverage_iff (vertices : List V) (contexts : List C)
    (laidback : V → C → Bool) :
    hasLaidbackCoverage vertices contexts laidback = true ↔
      ∀ v ∈ vertices, ∃ c ∈ contexts, laidback v c = true := by
  simp [hasLaidbackCoverage]

/-- Denominators of the conditionals for all summation rows and factors. -/
def hasParentSupport (vertices : List V) (rows : List Row)
    (parentMass : V → Row → Rat) : Bool :=
  rows.all fun row => vertices.all fun v => decide (0 < parentMass v row)

theorem has_parent_support_iff (vertices : List V) (rows : List Row)
    (parentMass : V → Row → Rat) :
    hasParentSupport vertices rows parentMass = true ↔
      ∀ row ∈ rows, ∀ v ∈ vertices, 0 < parentMass v row := by
  simp [hasParentSupport]

/-- Kernel substitution in Eq. (2). The factorization supplied by the caller
is for the weighted joint cell of a vertex and its parents on the event
that the vertex's mechanism is unchanged. -/
theorem recover_g_formula (vertices : List V) (rows : List Row)
    (natural weightedJoint parentMass : V → Row → Rat)
    (support : hasParentSupport vertices rows parentMass = true)
    (joint : ∀ row ∈ rows, ∀ v ∈ vertices,
      weightedJoint v row = natural v row * parentMass v row) :
    sumOver rows (fun row => productOver vertices (fun v => weightedJoint v row / parentMass v row)) =
      sumOver rows (fun row => productOver vertices (fun v => natural v row)) := by
  apply sum_congr
  intro row hrow
  apply product_congr
  intro v hv
  rw [joint row hrow v hv]
  apply Rat.mul_div_cancel
  intro zero
  have positive := (has_parent_support_iff vertices rows parentMass).mp support row hrow v hv
  rw [zero] at positive
  exact (by decide : ¬ (0 : Rat) < 0) positive

inductive Selector where
  | laidback
  | serious : Bool → Selector
  deriving DecidableEq

def binary : List Bool := [false, true]

def contexts : List Selector := [.laidback, .serious false, .serious true]

/-- W selects a laidback setting at W=0, and one of two hard interventions
on Y at W=1. The selector uses an independent fair bit at W=1. -/
def selectorMass (w : Bool) : Selector → Rat
  | .laidback => if w then 0 else 1
  | .serious _ => if w then 1/2 else 0

def naturalOutcome (second w y : Bool) : Rat :=
  let p : Rat := if !w then 1/2 else if second then 3/4 else 1/4
  if y then p else 1 - p

def outcomeMass (second w : Bool) (s : Selector) (y : Bool) : Rat :=
  match s with
  | .laidback => naturalOutcome second w y
  | .serious value => if value = y then 1 else 0

def observedCell (second w : Bool) (s : Selector) (y : Bool) : Rat :=
  (1/2 : Rat) * selectorMass w s * outcomeMass second w s y

def underLaidback (second y : Bool) : Rat :=
  sumOver binary fun w => (1/2 : Rat) * naturalOutcome second w y

theorem witness_kernels_normalized (second w : Bool) (s : Selector) :
    sumOver contexts (selectorMass w) = 1 ∧ sumOver binary (outcomeMass second w s) = 1 := by
  cases s with
  | laidback => cases second <;> cases w <;> decide +kernel
  | serious b => cases b <;> cases second <;> cases w <;> decide +kernel

theorem witness_kernels_nonnegative (second w : Bool) (s : Selector) (y : Bool) :
    0 ≤ selectorMass w s ∧ 0 ≤ outcomeMass second w s y := by
  cases s with
  | laidback => cases second <;> cases w <;> cases y <;> decide +kernel
  | serious b => cases b <;> cases second <;> cases w <;> cases y <;> decide +kernel

/-- Marginal support of the laidback selector setting does not imply support
with the parents of Y fixed to a target value. -/
theorem marginal_support_without_parent_overlap :
    sumOver binary (fun w => (1/2 : Rat) * selectorMass w .laidback) = 1/2 ∧
    (1/2 : Rat) * selectorMass true .laidback = 0 ∧
    hasLaidbackCoverage [false, true] contexts (fun onlyLaidback s =>
      !onlyLaidback || decide (s = .laidback)) = true := by
  decide +kernel

/-- Equal observational laws on the same labelled DAG can disagree about
the outcome under the all-laidback selector intervention. -/
theorem nonidentification_without_parent_overlap :
    (∀ w s y, observedCell false w s y = observedCell true w s y) ∧
    underLaidback false true = 3/8 ∧ underLaidback true true = 5/8 ∧
    naturalOutcome false true true = 1/4 ∧ naturalOutcome true true true = 3/4 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro w s y
  cases s with
  | laidback => cases w <;> cases y <;> decide +kernel
  | serious b => cases b <;> cases w <;> cases y <;> decide +kernel

end
end OpenCausalScience.Papers.LeeGhassamiShpitser2024.ContextSelectedGFormula
