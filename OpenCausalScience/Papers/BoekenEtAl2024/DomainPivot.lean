module
public import OpenCausalScience.Probability.FiniteSummation

/-! # Cross-domain identification by a domain pivot

Finite rational probability cells for Proposition 11, equation (8), and a
binary instance of the no-pivot construction in Appendix B of Boeken, Zoeter,
and Mooij (CLeaR 2024). Source:
https://proceedings.mlr.press/v236/boeken24a/boeken24a.pdf
-/

namespace OpenCausalScience.Papers.BoekenEtAl2024.DomainPivot

open Probability.FiniteSummation

@[expose] public section

variable {X Y Z : Type}

/-- Joint cells for the three variables in a domain. -/
abbrev Joint (X Y Z : Type) := X → Z → Y → Rat

def pivotMass (outcomes : List Y) (joint : Joint X Y Z) (x : X) (z : Z) : Rat :=
  sumOver outcomes (joint x z)

def pivotMoment (outcomes : List Y) (payoff : Y → Rat)
    (joint : Joint X Y Z) (x : X) (z : Z) : Rat :=
  sumOver outcomes (fun y => joint x z y * payoff y)

def pivotMean (outcomes : List Y) (payoff : Y → Rat)
    (joint : Joint X Y Z) (x : X) (z : Z) : Rat :=
  pivotMoment outcomes payoff joint x z / pivotMass outcomes joint x z

def targetMean (pivots : List Z) (outcomes : List Y) (payoff : Y → Rat)
    (target : Joint X Y Z) (x : X) : Rat :=
  sumOver pivots (pivotMoment outcomes payoff target x) /
    sumOver pivots (pivotMass outcomes target x)

/-- The reweighted source mean uses only the source joint and target pivot marginal. -/
def transportedMean (pivots : List Z) (outcomes : List Y) (payoff : Y → Rat)
    (source : Joint X Y Z) (targetMarginal : X → Z → Rat) (x : X) : Rat :=
  sumOver pivots (fun z => pivotMean outcomes payoff source x z * targetMarginal x z) /
    sumOver pivots (targetMarginal x)

private theorem sum_nonnegative {A : Type} (items : List A) (w : A → Rat)
    (nonnegative : ∀ a ∈ items, 0 ≤ w a) : 0 ≤ sumOver items w := by
  induction items with
  | nil => exact Rat.le_refl
  | cons a rest ih =>
    apply Rat.add_nonneg (nonnegative a List.mem_cons_self)
    exact ih fun b member => nonnegative b (List.mem_cons_of_mem _ member)

private theorem weight_eq_zero_of_sum_eq_zero {A : Type} (items : List A) (w : A → Rat)
    (nonnegative : ∀ a ∈ items, 0 ≤ w a) (zero : sumOver items w = 0) :
    ∀ a ∈ items, w a = 0 := by
  induction items with
  | nil => simp
  | cons a rest ih =>
    have head := nonnegative a List.mem_cons_self
    have nonnegRest : ∀ b ∈ rest, 0 ≤ w b := fun b member =>
      nonnegative b (List.mem_cons_of_mem _ member)
    have tail := sum_nonnegative rest w nonnegRest
    change w a + sumOver rest w = 0 at zero
    have headZero : w a = 0 := by grind
    have tailZero : sumOver rest w = 0 := by grind
    intro b member
    rcases List.mem_cons.mp member with equal | present
    · rw [equal, headZero]
    · exact ih nonnegRest tailZero b present

private theorem moment_zero_of_mass_zero (outcomes : List Y) (payoff : Y → Rat)
    (target : Joint X Y Z) (x : X) (z : Z)
    (nonnegative : ∀ y ∈ outcomes, 0 ≤ target x z y)
    (zero : pivotMass outcomes target x z = 0) :
    pivotMoment outcomes payoff target x z = 0 := by
  unfold pivotMoment
  rw [sum_congr outcomes _ (fun _ => 0) (fun y member => by
    rw [weight_eq_zero_of_sum_eq_zero outcomes (target x z) nonnegative zero y member,
      Rat.zero_mul])]
  clear nonnegative zero
  induction outcomes with
  | nil => rfl
  | cons y rest ih =>
    change 0 + sumOver rest (fun (_ : Y) => 0) = 0
    rw [Rat.zero_add, ih]

/-- Equation (8) on finite tables. Invariance is imposed on cells supported
by the target. Their source mass is required to be nonzero. -/
theorem transported_mean_eq (pivots : List Z) (outcomes : List Y) (payoff : Y → Rat)
    (source target : Joint X Y Z) (x : X)
    (nonnegative : ∀ z ∈ pivots, ∀ y ∈ outcomes, 0 ≤ target x z y)
    (_targetSupport : sumOver pivots (pivotMass outcomes target x) ≠ 0)
    (support : ∀ z ∈ pivots, pivotMass outcomes target x z ≠ 0 →
      pivotMass outcomes source x z ≠ 0)
    (invariant : ∀ z ∈ pivots, pivotMass outcomes source x z ≠ 0 →
      pivotMass outcomes target x z ≠ 0 →
      pivotMean outcomes payoff source x z = pivotMean outcomes payoff target x z) :
    transportedMean pivots outcomes payoff source (pivotMass outcomes target) x =
      targetMean pivots outcomes payoff target x := by
  unfold transportedMean targetMean
  rw [Rat.div_def, Rat.div_def]
  apply congrArg (· * (sumOver pivots (pivotMass outcomes target x))⁻¹)
  apply sum_congr
  intro z member
  by_cases zero : pivotMass outcomes target x z = 0
  · rw [zero, Rat.mul_zero,
      moment_zero_of_mass_zero outcomes payoff target x z (nonnegative z member) zero]
  · rw [invariant z member (support z member zero) zero, pivotMean, Rat.div_mul_cancel zero]

/-- Two target laws with the same pivot marginal give the same conditional
mean whenever both satisfy the transport premises with the same source law. -/
theorem target_mean_eq_of_same_pivot_marginal
    (pivots : List Z) (outcomes : List Y) (payoff : Y → Rat)
    (source first second : Joint X Y Z) (x : X)
    (firstNonnegative : ∀ z ∈ pivots, ∀ y ∈ outcomes, 0 ≤ first x z y)
    (secondNonnegative : ∀ z ∈ pivots, ∀ y ∈ outcomes, 0 ≤ second x z y)
    (firstTargetSupport : sumOver pivots (pivotMass outcomes first x) ≠ 0)
    (secondTargetSupport : sumOver pivots (pivotMass outcomes second x) ≠ 0)
    (firstSupport : ∀ z ∈ pivots, pivotMass outcomes first x z ≠ 0 →
      pivotMass outcomes source x z ≠ 0)
    (secondSupport : ∀ z ∈ pivots, pivotMass outcomes second x z ≠ 0 →
      pivotMass outcomes source x z ≠ 0)
    (firstInvariant : ∀ z ∈ pivots, pivotMass outcomes source x z ≠ 0 →
      pivotMass outcomes first x z ≠ 0 →
      pivotMean outcomes payoff source x z = pivotMean outcomes payoff first x z)
    (secondInvariant : ∀ z ∈ pivots, pivotMass outcomes source x z ≠ 0 →
      pivotMass outcomes second x z ≠ 0 →
      pivotMean outcomes payoff source x z = pivotMean outcomes payoff second x z)
    (same : pivotMass outcomes first = pivotMass outcomes second) :
    targetMean pivots outcomes payoff first x = targetMean pivots outcomes payoff second x := by
  rw [← transported_mean_eq pivots outcomes payoff source first x firstNonnegative
    firstTargetSupport firstSupport firstInvariant,
    ← transported_mean_eq pivots outcomes payoff source second x secondNonnegative
    secondTargetSupport secondSupport secondInvariant, same]

namespace XorExample

def bits : List Bool := [false, true]

def assignments : List (Bool × Bool × Bool) :=
  bits.flatMap (fun x => bits.flatMap (fun common => bits.map fun privateBit => (x, common, privateBit)))

/-- Both models use shared noise in the source domain. In the target domain,
the first model switches to independent noise and the second keeps shared noise. -/
def pivot (target second deployment common privateBit : Bool) : Bool :=
  Bool.xor deployment (if !second && deployment == target then privateBit else common)

def observed (target second deployment : Bool) : Joint Bool Bool Bool := fun x z y =>
  let count := assignments.countP fun (value, common, privateBit) =>
    let z' := pivot target second deployment common privateBit
    value == x && z' == z && Bool.xor z' common == y
  (count : Rat) / 8

def reward (y : Bool) : Rat := if y then 1 else 0

theorem source_equal (target x z y : Bool) :
    observed target false (!target) x z y = observed target true (!target) x z y := by
  cases target <;> cases x <;> cases z <;> cases y <;> decide +kernel

theorem target_pivot_equal (target x z : Bool) :
    pivotMass bits (observed target false target) x z =
      pivotMass bits (observed target true target) x z := by
  cases target <;> cases x <;> cases z <;> decide +kernel

theorem source_and_target_support (target second deployment x z : Bool) :
    pivotMass bits (observed target second deployment) x z = 1 / 4 := by
  cases target <;> cases second <;> cases deployment <;> cases x <;> cases z <;> decide +kernel

theorem target_means (target x : Bool) :
    targetMean bits bits reward (observed target false target) x = 1 / 2 ∧
      targetMean bits bits reward (observed target true target) x = reward target := by
  cases target <;> cases x <;> decide +kernel

theorem target_means_differ (target x : Bool) :
    targetMean bits bits reward (observed target false target) x ≠
      targetMean bits bits reward (observed target true target) x := by
  obtain ⟨first, second⟩ := target_means target x
  rw [first, second]
  cases target <;> decide +kernel

end XorExample

end

end OpenCausalScience.Papers.BoekenEtAl2024.DomainPivot
