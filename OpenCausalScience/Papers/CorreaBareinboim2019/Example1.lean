module
public import OpenCausalScience.Probability.FiniteSummation

/-! # Example 1: transporting `P*(y | x)` on Figure 1

Correa and Bareinboim, IJCAI-19, Example 1, Equation (1) and Figure 1(a–b)
on page 2, and Equations (17)–(18) on page 4. The source and target models are Markovian on
`W → X → Y` with `W → Y`, and each is given by its conditional tables
`P(w)`, `P(x | w)` and `P(y | x, w)` over finite value lists.

No selection node points to `Y` in either case, so both domains share the
table of `Y`. `transport_invariant_outcome` writes the target conditional as
`∑_w P(y | x, w) P*(w, x) / ∑_w P*(w, x)`, with `P(y | x, w)` computed from the
source joint and `P*(w, x)` from the target margin. In case C2 the selection
node points to `X`, and `equation_18` gives Equation (18) with
`P*(x | w)` from the target margin and `P(w)` from the source joint. In case
C1 it points to `W`, and `equation_1` gives Equation (1) with `P(x | w)` from
the source joint and `P*(w)` from the target margin.

The source states the formulas without a positivity condition. The theorems
assume that `P(w, x) ≠ 0` in the source wherever `P*(w, x) ≠ 0` in the
target, stated through the tables that the two domains do not share.
Sources:
https://www.ijcai.org/proceedings/2019/0230.pdf#page=2
https://www.ijcai.org/proceedings/2019/0230.pdf#page=4
-/

namespace OpenCausalScience.Papers.CorreaBareinboim2019.Example1

open Probability.FiniteSummation

@[expose] public section

variable {W X Y : Type}

/-- A Markovian model on Figure 1 given by its conditional tables. -/
structure Tables (W X Y : Type) where
  pw : W → Rat
  px : W → X → Rat
  py : W → X → Y → Rat

namespace Tables

variable (m : Tables W X Y)

def joint (w : W) (x : X) (y : Y) : Rat := m.pw w * m.px w x * m.py w x y

/-- `P(w, x)`. -/
def margin (ys : List Y) (w : W) (x : X) : Rat := sumOver ys (m.joint w x)

/-- `P(y | x, w)` computed from the joint. -/
def outcomeGiven (ys : List Y) (w : W) (x : X) (y : Y) : Rat := m.joint w x y / m.margin ys w x

/-- `P(y | x)` computed from the joint. -/
def conditional (ws : List W) (ys : List Y) (x : X) (y : Y) : Rat :=
  sumOver ws (fun w => m.joint w x y) / sumOver ws (fun w => m.margin ys w x)

/-- `P(w)` computed from the joint. -/
def rootMass (xs : List X) (ys : List Y) (w : W) : Rat := sumOver xs (m.margin ys w)

/-- `P(x | w)` computed from the joint. -/
def treatmentGiven (xs : List X) (ys : List Y) (w : W) (x : X) : Rat :=
  m.margin ys w x / m.rootMass xs ys w

theorem margin_eq (ys : List Y) (normalY : ∀ w x, sumOver ys (m.py w x) = 1) (w : W) (x : X) :
    m.margin ys w x = m.pw w * m.px w x := by
  unfold margin joint
  rw [sum_mul_left, normalY w x, Rat.mul_one]

theorem rootMass_eq (xs : List X) (ys : List Y) (normalX : ∀ w, sumOver xs (m.px w) = 1)
    (normalY : ∀ w x, sumOver ys (m.py w x) = 1) (w : W) : m.rootMass xs ys w = m.pw w := by
  unfold rootMass
  rw [sum_congr xs _ _ fun x _ => m.margin_eq ys normalY w x, sum_mul_left, normalX w,
    Rat.mul_one]

end Tables

private theorem quotient_times (p q : Rat) : q / p * p = (if p = 0 then 0 else q) := by
  by_cases zero : p = 0
  · rw [ite_eq_left zero, zero, Rat.mul_zero]
  · rw [ite_eq_right zero, Rat.div_mul_cancel zero]

/-- The target conditional from the source outcome kernel and the target
margin on `(W, X)`. -/
theorem transport_invariant_outcome (ws : List W) (ys : List Y) (m m' : Tables W X Y)
    (sameY : ∀ w x y, m'.py w x y = m.py w x y) (normalY : ∀ w x, sumOver ys (m.py w x) = 1)
    (x : X) (support : ∀ w ∈ ws, m'.margin ys w x ≠ 0 → m.pw w * m.px w x ≠ 0) (y : Y) :
    m'.conditional ws ys x y =
      sumOver ws (fun w => m.outcomeGiven ys w x y * m'.margin ys w x) /
        sumOver ws (fun w => m'.margin ys w x) := by
  have normalY' : ∀ w x, sumOver ys (m'.py w x) = 1 := fun w x => by
    rw [← normalY w x]
    exact sum_congr ys _ _ fun y _ => sameY w x y
  unfold Tables.conditional
  apply congrArg (· / _)
  apply sum_congr
  intro w inside
  by_cases zero : m'.margin ys w x = 0
  · rw [zero, Rat.mul_zero]
    rw [m'.margin_eq ys normalY'] at zero
    unfold Tables.joint
    rw [zero, Rat.zero_mul]
  · have positive := support w inside zero
    have kernel : m.outcomeGiven ys w x y = m.py w x y := by
      rw [Tables.outcomeGiven, m.margin_eq ys normalY, Tables.joint,
        Rat.mul_comm (m.pw w * m.px w x), Rat.mul_div_cancel positive]
    rw [kernel, m'.margin_eq ys normalY', Tables.joint, sameY, Rat.mul_comm (m.py w x y)]

/-- Case C2, Equation (18). The selection node points to `X`. -/
theorem equation_18 (ws : List W) (xs : List X) (ys : List Y) (m m' : Tables W X Y)
    (sameW : ∀ w, m'.pw w = m.pw w) (sameY : ∀ w x y, m'.py w x y = m.py w x y)
    (normalX : ∀ w, sumOver xs (m.px w) = 1) (normalX' : ∀ w, sumOver xs (m'.px w) = 1)
    (normalY : ∀ w x, sumOver ys (m.py w x) = 1)
    (x : X) (support : ∀ w ∈ ws, m.pw w * m'.px w x ≠ 0 → m.px w x ≠ 0) (y : Y) :
    m'.conditional ws ys x y =
      sumOver ws (fun w => m.outcomeGiven ys w x y * m'.treatmentGiven xs ys w x *
          m.rootMass xs ys w) /
        sumOver ws (fun w => m'.treatmentGiven xs ys w x * m.rootMass xs ys w) := by
  have normalY' : ∀ w x, sumOver ys (m'.py w x) = 1 := fun w x => by
    rw [← normalY w x]
    exact sum_congr ys _ _ fun y _ => sameY w x y
  have weight : ∀ w, m'.treatmentGiven xs ys w x * m.rootMass xs ys w = m'.margin ys w x := by
    intro w
    rw [Tables.treatmentGiven, m'.rootMass_eq xs ys normalX' normalY', m.rootMass_eq xs ys normalX
      normalY, ← sameW, quotient_times, m'.margin_eq ys normalY']
    by_cases zero : m'.pw w = 0
    · rw [ite_eq_left zero, zero, Rat.zero_mul]
    · rw [ite_eq_right zero]
  have marginSupport : ∀ w ∈ ws, m'.margin ys w x ≠ 0 → m.pw w * m.px w x ≠ 0 := by
    intro w inside nonzero
    rw [m'.margin_eq ys normalY', sameW] at nonzero
    have treatment := support w inside nonzero
    intro product
    rcases Rat.mul_eq_zero.mp product with root | branch
    · exact nonzero (by rw [root, Rat.zero_mul])
    · exact treatment branch
  rw [transport_invariant_outcome ws ys m m' sameY normalY x marginSupport y]
  congr 1
  · exact sum_congr ws _ _ fun w _ => by rw [Rat.mul_assoc, weight]
  · exact sum_congr ws _ _ fun w _ => (weight w).symm

/-- Case C1, Equation (1). The selection node points to `W`. -/
theorem equation_1 (ws : List W) (xs : List X) (ys : List Y) (m m' : Tables W X Y)
    (sameX : ∀ w x, m'.px w x = m.px w x) (sameY : ∀ w x y, m'.py w x y = m.py w x y)
    (normalX : ∀ w, sumOver xs (m.px w) = 1) (normalX' : ∀ w, sumOver xs (m'.px w) = 1)
    (normalY : ∀ w x, sumOver ys (m.py w x) = 1)
    (x : X) (support : ∀ w ∈ ws, m'.pw w * m.px w x ≠ 0 → m.pw w ≠ 0) (y : Y) :
    m'.conditional ws ys x y =
      sumOver ws (fun w => m.outcomeGiven ys w x y * m.treatmentGiven xs ys w x *
          m'.rootMass xs ys w) /
        sumOver ws (fun w => m.treatmentGiven xs ys w x * m'.rootMass xs ys w) := by
  have normalY' : ∀ w x, sumOver ys (m'.py w x) = 1 := fun w x => by
    rw [← normalY w x]
    exact sum_congr ys _ _ fun y _ => sameY w x y
  have weight : ∀ w ∈ ws, m.treatmentGiven xs ys w x * m'.rootMass xs ys w = m'.margin ys w x := by
    intro w inside
    rw [Tables.treatmentGiven, m.rootMass_eq xs ys normalX normalY,
      m'.rootMass_eq xs ys normalX' normalY', m.margin_eq ys normalY, m'.margin_eq ys normalY',
      sameX]
    by_cases zero : m'.pw w * m.px w x = 0
    · rw [zero]
      rcases Rat.mul_eq_zero.mp zero with root | branch
      · rw [root, Rat.mul_zero]
      · rw [branch, Rat.mul_zero, Rat.div_def, Rat.zero_mul, Rat.zero_mul]
    · have root := support w inside zero
      rw [Rat.mul_comm (m.pw w), Rat.mul_div_cancel root, Rat.mul_comm]
  have marginSupport : ∀ w ∈ ws, m'.margin ys w x ≠ 0 → m.pw w * m.px w x ≠ 0 := by
    intro w inside nonzero
    rw [m'.margin_eq ys normalY', sameX] at nonzero
    have root := support w inside nonzero
    intro product
    rcases Rat.mul_eq_zero.mp product with zero | branch
    · exact root zero
    · exact nonzero (by rw [branch, Rat.mul_zero])
  rw [transport_invariant_outcome ws ys m m' sameY normalY x marginSupport y]
  congr 1
  · exact sum_congr ws _ _ fun w inside => by rw [Rat.mul_assoc, weight w inside]
  · exact sum_congr ws _ _ fun w inside => (weight w inside).symm

end

end OpenCausalScience.Papers.CorreaBareinboim2019.Example1
