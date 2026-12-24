import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CliqueRootRecording
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Rational event masses and a deterministic search through positive
rational reset rates. -/

namespace CtfLean.RationalWitnessWeights

open WorldTerms FiniteExogenous FiniteProductLaw KernelSemantics KernelFactorization
open CliqueRootRecording ParentRecording
open scoped BigOperators

def IsRational (value : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = value

theorem isRational_rat (q : ℚ) : IsRational (q : ℝ) := ⟨q, rfl⟩
theorem isRational_zero : IsRational 0 := ⟨0, Rat.cast_zero⟩
theorem isRational_one : IsRational 1 := ⟨1, Rat.cast_one⟩
theorem isRational_nat (n : ℕ) : IsRational (n : ℝ) := ⟨n, Rat.cast_natCast _⟩

theorem IsRational.add {a b : ℝ} : IsRational a → IsRational b → IsRational (a + b) := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨a + b, Rat.cast_add _ _⟩

theorem IsRational.sub {a b : ℝ} : IsRational a → IsRational b → IsRational (a - b) := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨a - b, Rat.cast_sub _ _⟩

theorem IsRational.mul {a b : ℝ} : IsRational a → IsRational b → IsRational (a * b) := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨a * b, Rat.cast_mul _ _⟩

theorem IsRational.div {a b : ℝ} : IsRational a → IsRational b → IsRational (a / b) := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨a / b, Rat.cast_div _ _⟩

theorem finset_sum_isRational {A : Type*} (indices : Finset A) (f : A → ℝ)
    (rational : ∀ a ∈ indices, IsRational (f a)) : IsRational (∑ a ∈ indices, f a) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isRational_zero
  | insert a rest absent ih =>
    rw [Finset.sum_insert absent]
    exact (rational a (Finset.mem_insert_self _ _)).add
      (ih fun b member => rational b (Finset.mem_insert_of_mem member))

theorem finset_prod_isRational {A : Type*} (indices : Finset A) (f : A → ℝ)
    (rational : ∀ a ∈ indices, IsRational (f a)) : IsRational (∏ a ∈ indices, f a) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using isRational_one
  | insert a rest absent ih =>
    rw [Finset.prod_insert absent]
    exact (rational a (Finset.mem_insert_self _ _)).mul
      (ih fun b member => rational b (Finset.mem_insert_of_mem member))

def RationalMass {A : Type*} (law : FiniteLaw A ℝ) : Prop :=
  ∀ event, IsRational (mass law event)

def RationalRows {A : Type*} (law : FiniteLaw A ℝ) : Prop :=
  ∀ entry ∈ law.rows, IsRational entry.2

theorem rationalMass_of_rows {A : Type*} (law : FiniteLaw A ℝ)
    (rational : RationalRows law) : RationalMass law := by
  classical
  intro event
  unfold mass eventMass
  have each (rows : List (A × ℝ)) (rationals : ∀ entry ∈ rows, IsRational entry.2) :
      IsRational (rowMass event rows) := by
    induction rows with
    | nil => exact isRational_zero
    | cons entry rest ih =>
      obtain ⟨state, weight⟩ := entry
      have head : IsRational (if event state then weight else 0) := by
        split
        · exact rationals _ List.mem_cons_self
        · exact isRational_zero
      exact head.add (ih (fun other member => rationals other (List.mem_cons_of_mem _ member)))
  exact each _ rational

theorem finiteMass_isRational {A : Type*} [Fintype A] (weight : A → ℝ)
    (rational : ∀ state, IsRational (weight state)) (event : A → Prop) :
    IsRational (finiteMass weight event) := by
  classical
  unfold finiteMass
  apply finset_sum_isRational
  intro state _
  split
  · exact rational state
  · exact isRational_zero

theorem productWeight_isRational {R : Type*} {D : R → Type*} [Fintype R]
    (weight : (r : R) → D r → ℝ) (rational : ∀ r a, IsRational (weight r a))
    (state : (r : R) → D r) : IsRational (productWeight weight state) :=
  finset_prod_isRational _ _ (fun r _ => rational r (state r))

theorem productLaw_rationalMass {R : Type*} {D : R → Type*} [Fintype R] [DecidableEq R]
    [∀ r, Fintype (D r)] (weight : (r : R) → D r → ℝ)
    (rational : ∀ r a, IsRational (weight r a))
    (nonnegative : ∀ r a, 0 ≤ weight r a) (normalized : ∀ r, ∑ a, weight r a = 1) :
    RationalMass (ofProduct weight nonnegative normalized) := by
  intro event
  rw [ofProduct_mass]
  exact finiteMass_isRational (productWeight weight) (productWeight_isRational weight rational) event

theorem productLaw_rationalRows {R : Type*} {D : R → Type*} [Fintype R] [DecidableEq R]
    [∀ r, Fintype (D r)] (weight : (r : R) → D r → ℝ)
    (rational : ∀ r a, IsRational (weight r a))
    (nonnegative : ∀ r a, 0 ≤ weight r a) (normalized : ∀ r, ∑ a, weight r a = 1) :
    RationalRows (ofProduct weight nonnegative normalized) := by
  intro entry listed
  unfold ofProduct WeightedCompression.ofProbability at listed
  obtain ⟨state, _, same⟩ := List.mem_map.mp listed
  rw [← same]
  exact finiteMass_isRational (productWeight weight) (productWeight_isRational weight rational) _

/-- Each step in the reset-rate search is a positive rational number. -/
def searchRate (step : ℕ) : ℚ := 1 / ((step : ℚ) + 1)

theorem searchRate_cast (step : ℕ) : (searchRate step : ℝ) = 1 / ((step : ℝ) + 1) := by
  simp [searchRate]

theorem searchRate_pos (step : ℕ) : 0 < (searchRate step : ℝ) := by
  rw [searchRate_cast]
  positivity

theorem searchRate_le_one (step : ℕ) : (searchRate step : ℝ) ≤ 1 := by
  rw [searchRate_cast]
  apply (div_le_one (by positivity : (0 : ℝ) < step + 1)).mpr
  exact le_add_of_nonneg_left (Nat.cast_nonneg step)

theorem searchRate_eventually_contrast (first second : ℝ → ℝ)
    (firstContinuous : Continuous first) (secondContinuous : Continuous second)
    (different : first 0 ≠ second 0) :
    ∃ start : ℕ, ∀ step ≥ start, first (searchRate step : ℝ) ≠ second (searchRate step : ℝ) := by
  have contrastOpen : IsOpen {e | first e ≠ second e} := isOpen_ne_fun firstContinuous secondContinuous
  obtain ⟨delta, positive, ball⟩ := Metric.isOpen_iff.mp contrastOpen 0 different
  obtain ⟨start, firstSmall⟩ := exists_nat_one_div_lt positive
  refine ⟨start, fun step later => ball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (searchRate_pos step), searchRate_cast]
  have lower : 0 < (start : ℝ) + 1 := by positivity
  have denominators : (start : ℝ) + 1 ≤ (step : ℝ) + 1 :=
    add_le_add (Nat.cast_le.mpr later) le_rfl
  exact (one_div_le_one_div_of_le lower denominators).trans_lt firstSmall

section Recording

variable {V : Type} {Recorded : V → Type} {graph : Graph V}
variable [∀ x, Fintype (ParentValues Recorded graph x)]

theorem resetWeight_isRational (q : ℚ) (x : V) (state : Option (ParentValues Recorded graph x)) :
    IsRational (resetWeight (q : ℝ) x state) := by
  cases state with
  | none => exact isRational_one.sub (isRational_rat q)
  | some _ => exact (isRational_rat q).div (isRational_nat _)

variable [Fintype V] [DecidableEq V] {State : Type*} {OtherState : Type*}

theorem resetLaw_rationalRows (reference : Valuation Recorded) (q : ℚ) (low : 0 ≤ (q : ℝ)) (high : (q : ℝ) ≤ 1) :
    RationalRows (resetLaw (graph := graph) reference (q : ℝ) low high) :=
  productLaw_rationalRows (resetWeight (graph := graph) (q : ℝ)) (resetWeight_isRational q) _ _

theorem recorded_product_rationalMass (law : FiniteLaw State ℝ) (rational : RationalMass law)
    (reference : Valuation Recorded) (q : ℚ) (low : 0 ≤ (q : ℝ)) (high : (q : ℝ) ≤ 1) :
    RationalMass (RelabelProductLaw.product law (resetLaw (graph := graph) reference (q : ℝ) low high)) := by
  intro event
  rw [mass_product_resetLaw]
  unfold resetMixMass
  exact finset_sum_isRational _ _ (fun noise _ =>
    (rational _).mul (productWeight_isRational _ (resetWeight_isRational q) noise))

/-- Finite prescribed-rate search preserves the exact event contrast for
every sufficiently late step, even before assuming the input law rational. -/
theorem recorded_searchRate_eventually_contrast
    (reference : Valuation Recorded) (left : FiniteLaw State ℝ) (right : FiniteLaw OtherState ℝ)
    (firstEvent : State × ResetNoise Recorded graph → Prop)
    (secondEvent : OtherState × ResetNoise Recorded graph → Prop)
    (different : mass left (fun state => firstEvent (state, fun _ => none)) ≠
      mass right (fun state => secondEvent (state, fun _ => none))) :
    ∃ start, ∀ step ≥ start,
      mass (RelabelProductLaw.product left (resetLaw (graph := graph) reference (searchRate step : ℝ)
        (searchRate_pos step).le (searchRate_le_one step))) firstEvent ≠
      mass (RelabelProductLaw.product right (resetLaw (graph := graph) reference (searchRate step : ℝ)
        (searchRate_pos step).le (searchRate_le_one step))) secondEvent := by
  have atZero : resetMixMass left firstEvent 0 ≠ resetMixMass right secondEvent 0 := by
    rw [resetMixMass_zero, resetMixMass_zero]
    exact different
  obtain ⟨start, persists⟩ := searchRate_eventually_contrast
    (resetMixMass left firstEvent) (resetMixMass right secondEvent)
    (resetMixMass_continuous left firstEvent) (resetMixMass_continuous right secondEvent) atZero
  refine ⟨start, fun step later => ?_⟩
  rw [mass_product_resetLaw, mass_product_resetLaw]
  exact persists step later

end Recording

#print axioms searchRate_eventually_contrast
#print axioms recorded_product_rationalMass
#print axioms recorded_searchRate_eventually_contrast

end CtfLean.RationalWitnessWeights
