module
public import Std

/-! Tikka and Karvanen (2025), Theorem 6 and Appendix A, arXiv:2411.03848v2.
The binary pair uses the appendix kernels at `γ = 1/4`. Each table cell is
computed from those kernels along a path of any finite length. -/

namespace OpenCausalScience.Papers.TikkaKarvanen2025.SelfCensoring

@[expose] public section

/-- `p` is the probability that the underlying target is false. The same
Bernoulli mass is the probability of a missing first response given the target. -/
def targetMass (p : Rat) (x : Bool) : Rat := if x then 1 - p else p

def firstJoint (p : Rat) (x first : Bool) : Rat :=
  targetMass p x * (if first then 1 - targetMass p x else targetMass p x)

/-- Once a response is missing, its successor is missing with probability one. -/
def transition (previous next : Bool) : Rat :=
  if previous then 1 / 2 else if next then 0 else 1

def tailWeight (previous : Bool) : List Bool → Rat
  | [] => 1
  | next :: rest => transition previous next * tailWeight next rest

def pathJoint (p : Rat) (x first : Bool) (rest : List Bool) : Rat :=
  firstJoint p x first * tailWeight first rest

def lastResponse (previous : Bool) : List Bool → Bool
  | [] => previous
  | next :: rest => lastResponse next rest

theorem tail_weight_zero_of_missing_first_observed_last (rest : List Bool)
    (lastObserved : lastResponse false rest = true) : tailWeight false rest = 0 := by
  induction rest with
  | nil => simp [lastResponse] at lastObserved
  | cons next rest ih =>
    cases next with
    | false =>
      have zero := ih (by simpa only [lastResponse] using lastObserved)
      simp [tailWeight, transition, zero, Rat.mul_zero]
    | true => simp [tailWeight, transition, Rat.zero_mul]

/-- Mass of a cell recording all indicators and the target proxy. -/
def observedCell (p : Rat) (first : Bool) (rest : List Bool) (proxy : Option Bool) : Rat :=
  (match proxy with
   | none => if lastResponse first rest then 0 else firstJoint p false first + firstJoint p true first
   | some x => if lastResponse first rest then firstJoint p x first else 0) * tailWeight first rest

theorem observed_laws_equal (first : Bool) (rest : List Bool) (proxy : Option Bool) :
    observedCell (1 / 4) first rest proxy = observedCell (3 / 4) first rest proxy := by
  have atOne (x : Bool) : firstJoint (1 / 4) x true = firstJoint (3 / 4) x true := by
    cases x <;> decide +kernel
  have atZero : firstJoint (1 / 4) false false + firstJoint (1 / 4) true false =
      firstJoint (3 / 4) false false + firstJoint (3 / 4) true false := by decide +kernel
  cases first with
  | false =>
    cases proxy with
    | none => simp [observedCell, atZero]
    | some x => cases last : lastResponse false rest with
      | false => simp [observedCell, last]
      | true => simp [observedCell, last, tail_weight_zero_of_missing_first_observed_last rest last,
          Rat.mul_zero]
  | true => cases proxy <;> simp [observedCell, atOne]

/-- Sum of all tail weights, computed recursively by conditioning on the next indicator. -/
def totalTail : Nat → Bool → Rat
  | 0, _ => 1
  | n + 1, first => transition first false * totalTail n false + transition first true * totalTail n true

theorem total_tail_one (n : Nat) (first : Bool) : totalTail n first = 1 := by
  induction n generalizing first with
  | zero => rfl
  | succ n ih =>
    cases first <;> simp only [totalTail, ih] <;> decide +kernel

def targetMarginal (p : Rat) (n : Nat) (x : Bool) : Rat :=
  firstJoint p x false * totalTail n false + firstJoint p x true * totalTail n true

theorem target_marginals_differ (n : Nat) :
    targetMarginal (1 / 4) n false = 1 / 4 ∧ targetMarginal (3 / 4) n false = 3 / 4 := by
  simp only [targetMarginal, total_tail_one]
  decide +kernel

/-- No functional of the recorded law can return the target marginal in both
models. This holds even if the functional may inspect every response word. -/
theorem no_target_marginal_recovery (n : Nat)
    (recover : (Bool → List Bool → Option Bool → Rat) → Rat) :
    ¬ (recover (observedCell (1 / 4)) = targetMarginal (1 / 4) n false ∧
      recover (observedCell (3 / 4)) = targetMarginal (3 / 4) n false) := by
  rintro ⟨first, second⟩
  have same : observedCell (1 / 4) = observedCell (3 / 4) := by
    funext first rest proxy
    exact observed_laws_equal first rest proxy
  have eq := first.symm.trans ((congrArg recover same).trans second)
  rw [(target_marginals_differ n).1, (target_marginals_differ n).2] at eq
  exact (by decide +kernel : (1 / 4 : Rat) ≠ 3 / 4) eq

theorem path_weights_nonnegative (n : Nat) (x first : Bool) (rest : List Bool)
    (p : Rat) (model : p = 1 / 4 ∨ p = 3 / 4) :
    0 ≤ pathJoint p x first rest ∧
      targetMarginal p n false + targetMarginal p n true = 1 := by
  have tailNonnegative (previous : Bool) (word : List Bool) : 0 ≤ tailWeight previous word := by
    induction word generalizing previous with
    | nil => cases previous <;> decide +kernel
    | cons next word ih =>
      have step : 0 ≤ transition previous next := by cases previous <;> cases next <;> decide +kernel
      exact Rat.mul_nonneg step (ih next)
  constructor
  · have head : 0 ≤ firstJoint p x first := by
      rcases model with rfl | rfl <;> cases x <;> cases first <;> decide +kernel
    exact Rat.mul_nonneg head (tailNonnegative first rest)
  · rcases model with rfl | rfl <;> simp only [targetMarginal, total_tail_one] <;> decide +kernel

def monotoneTail (previous : Bool) : List Bool → Bool
  | [] => true
  | next :: rest => (previous || !next) && monotoneTail next rest

/-- Count the observed predecessors, including the predecessor of the first drop. -/
def observedPredecessors (previous : Bool) : List Bool → Nat
  | [] => 0
  | next :: rest => if previous then observedPredecessors next rest + 1 else observedPredecessors next rest

theorem tail_weight_closed_form (previous : Bool) (rest : List Bool) :
    tailWeight previous rest =
      if monotoneTail previous rest then (1 / 2 : Rat) ^ observedPredecessors previous rest else 0 := by
  induction rest generalizing previous with
  | nil => cases previous <;> decide +kernel
  | cons next rest ih =>
    cases previous <;> cases next <;>
      simp [tailWeight, transition, monotoneTail, observedPredecessors, ih, Rat.zero_mul, Rat.one_mul]
    all_goals
      split <;> simp [*, Rat.pow_succ, Rat.mul_comm]

/-- Appendix A writes `2⁻ᶜ` with `c` counting observed tail indicators. The
transition from an observed first response to a missing second one adds a
factor of `1/2` even when that count is zero. -/
theorem appendix_first_drop_discrepancy :
    pathJoint (1 / 4) false true [false] = 3 / 32 ∧
      pathJoint (1 / 4) false true [false] ≠ 3 * (1 / 16) := by decide +kernel

/-- Figure 3(b) has four indicators. All-missing and complete cases both have
positive mass; observing the target after a missing first response is impossible. -/
theorem figure3b_cells :
    observedCell (1 / 4) false [false, false, false] none = 5 / 8 ∧
    observedCell (1 / 4) true [true, true, true] (some false) = 3 / 128 ∧
    observedCell (1 / 4) false [false, false, true] (some false) = 0 := by decide +kernel

end

end OpenCausalScience.Papers.TikkaKarvanen2025.SelfCensoring
