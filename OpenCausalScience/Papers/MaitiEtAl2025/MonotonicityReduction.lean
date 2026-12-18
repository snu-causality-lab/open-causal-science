module
public import OpenCausalScience.Probability.FiniteMass

/-! Binary part of the Monotonicity Reduction Lemma (Lemma 2,
Equations (11) and (12)), and the impossible reversed response from
Definition 3. The two worlds fix the same nonmonotone parents and are
ordered on the monotone parents of the response. At this step all
other counterfactual assignments are represented by one event.

Source: https://doi.org/10.1609/AAAI.V39I25.34888 -/

namespace OpenCausalScience.Papers.MaitiEtAl2025.MonotonicityReduction

@[expose] public section

open Probability.FiniteMass (mass)

inductive Assignment where
  | lower | upper
  deriving DecidableEq, Repr

structure Term where
  assignment : Assignment
  response : Bool
  subtract : Bool := false
  deriving DecidableEq, Repr

/-- Retain a single assignment, emit an empty event, or take one of the two
published differences. The last argument selects the response retained
in the difference rule. -/
def reduce (lowerValue upperValue differenceValue : Bool) : List Term :=
  match lowerValue, upperValue, differenceValue with
  | false, false, _ => [⟨.upper, false, false⟩]
  | true, true, _ => [⟨.lower, true, false⟩]
  | true, false, _ => []
  | false, true, true => [⟨.upper, true, false⟩, ⟨.lower, true, true⟩]
  | false, true, false => [⟨.lower, false, false⟩, ⟨.upper, false, true⟩]

variable {Ω : Type}

/-- Nondecreasing binary response on every atom in the two ordered worlds. -/
def Ordered (lower upper : Ω → Bool) : Prop :=
  ∀ atom, lower atom = true → upper atom = true

def evalTerm (atoms : List Ω) (weight : Ω → Rat) (other lower upper : Ω → Bool)
    (term : Term) : Rat :=
  let response := match term.assignment with
    | .lower => lower
    | .upper => upper
  let value := mass atoms weight (fun atom => other atom && (response atom == term.response))
  if term.subtract then -value else value

private theorem mass_zero (atoms : List Ω) (weight : Ω → Rat) :
    mass atoms weight (fun _ => false) = 0 := by
  induction atoms with
  | nil => rfl
  | cons n ns ih => simpa [mass, Rat.zero_add] using ih

private theorem partition (atoms : List Ω) (weight : Ω → Rat) (event cell : Ω → Bool) :
    mass atoms weight (fun atom => event atom && !cell atom) +
        mass atoms weight (fun atom => event atom && cell atom) =
      mass atoms weight event := by
  have parts := Probability.FiniteMass.sum_masses_of_partition [false, true]
    (by decide) atoms weight cell (by intro atom _; cases cell atom <;> decide) event
  have isFalse (atom : Ω) : decide (cell atom = false) = !cell atom := by
    cases cell atom <;> rfl
  have isTrue (atom : Ω) : decide (cell atom = true) = cell atom := by
    cases cell atom <;> rfl
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero,
    isFalse, isTrue] using parts

/-- Every signed expression returned by the binary reduction has the same
mass as the original pair of counterfactual assignments. -/
theorem reduction_preserves_mass (atoms : List Ω) (weight : Ω → Rat)
    (other lower upper : Ω → Bool) (ordered : Ordered lower upper)
    (lowerValue upperValue differenceValue : Bool) :
    mass atoms weight (fun atom =>
      other atom && (lower atom == lowerValue) && (upper atom == upperValue)) =
      ((reduce lowerValue upperValue differenceValue).map
        (evalTerm atoms weight other lower upper)).sum := by
  have no10 (atom : Ω) (how : lower atom = true) (nah : upper atom = false) : False := by
    have yes := ordered atom how
    rw [nah] at yes
    contradiction
  have equal00 :
      (fun atom => other atom && (lower atom == false) && (upper atom == false)) =
        (fun atom => other atom && (upper atom == false)) := by
    funext atom
    cases l : lower atom <;> cases u : upper atom <;> first | exact (no10 atom l u).elim | simp_all
  have equal11 :
      (fun atom => other atom && (lower atom == true) && (upper atom == true)) =
        (fun atom => other atom && (lower atom == true)) := by
    funext atom
    cases l : lower atom <;> cases u : upper atom <;> first | exact (no10 atom l u).elim | simp_all
  have equal10 :
      (fun atom => other atom && (lower atom == true) && (upper atom == false)) =
        (fun _ => false) := by
    funext atom
    cases l : lower atom <;> cases u : upper atom <;> first | exact (no10 atom l u).elim | simp_all
  have high : (fun atom => (other atom && upper atom) && lower atom) =
      (fun atom => other atom && lower atom) := by
    funext atom
    cases l : lower atom <;> cases u : upper atom <;> first | exact (no10 atom l u).elim | simp_all
  have low : (fun atom => (other atom && !lower atom) && !upper atom) =
      (fun atom => other atom && !upper atom) := by
    funext atom
    cases l : lower atom <;> cases u : upper atom <;> first | exact (no10 atom l u).elim | simp_all
  have highGap : (fun atom => (other atom && upper atom) && !lower atom) =
      (fun atom => (other atom && !lower atom) && upper atom) := by
    funext atom
    cases lower atom <;> cases upper atom <;> simp
  have highPart := partition atoms weight (fun atom => other atom && upper atom) lower
  rw [high, highGap] at highPart
  have lowPart := partition atoms weight (fun atom => other atom && !lower atom) upper
  rw [low, Rat.add_comm] at lowPart
  have eqFalse (b : Bool) : (b == false) = !b := by cases b <;> rfl
  have eqTrue (b : Bool) : (b == true) = b := by cases b <;> rfl
  cases lowerValue <;> cases upperValue <;> cases differenceValue <;>
    simp only [reduce, evalTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Rat.add_zero, equal00, equal11, equal10, mass_zero] <;>
    simp only [eqFalse, eqTrue, Bool.false_eq_true, ite_false, ite_true]
  · rw [← lowPart, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
  · rw [← highPart, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

end
end OpenCausalScience.Papers.MaitiEtAl2025.MonotonicityReduction
