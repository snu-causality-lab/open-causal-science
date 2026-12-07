module
public import OpenCausalScience.Papers.ChenPearl2013.OddsRatio

/-! # Two distributions for Figure 5

Chen and Pearl (2013), "A simple criterion for controlling selection bias",
AISTATS 2013, PMLR 31:170–177, <https://proceedings.mlr.press/v31/chen13b.html>.

Figure 5 (p. 172) has `W → X`, `W → Y`, `X → Y` and `W → S`, and Section
3.1.3 concludes from its Type 3 resilient path that `OR(Y, X)` is not
`G`-recoverable (Theorem 1). Here are two distributions that factor along
Figure 5 as `P(w) P(x | w) P(y | x, w) P(s | w)`. They share `P(x | w)` and
`P(y | x, w)` and differ in `P(w)` and `P(s | w)`, with `P(w) P(S = 1 | w)`
equal. They therefore agree on the selected distribution `P(w, x, y | S = 1)`,
while `OR(Y, X)` is `25/9` under the first and `99/35` under the second.
-/

namespace OpenCausalScience.Papers.ChenPearl2013.NonRecoverable

open OpenCausalScience.Probability
open FiniteLaw
open OpenCausalScience.Papers.ChenPearl2013.OddsRatio

@[expose] public section

/-- An outcome `(w, x, y, s)`. -/
abbrev Outcome := Bool × Bool × Bool × Bool

def outcomes : List Outcome :=
  [false, true].flatMap fun w => [false, true].flatMap fun x => [false, true].flatMap fun y =>
    [false, true].map fun s => (w, x, y, s)

/-- `P(X = x | W = w)`. -/
def treatment (_ x : Bool) : Rat := if x then 1 / 2 else 1 / 2

/-- `P(Y = 1 | X = x, W = w)`. -/
def outcomeTrue (w x : Bool) : Rat :=
  match w, x with
  | false, false => 1 / 4
  | false, true => 1 / 2
  | true, false => 1 / 2
  | true, true => 3 / 4

/-- `P(Y = y | X = x, W = w)`. -/
def outcome (w x y : Bool) : Rat := if y then outcomeTrue w x else 1 - outcomeTrue w x

/-- `P(W = w)` under the two distributions. -/
def covariate₁ (_ : Bool) : Rat := 1 / 2
def covariate₂ (w : Bool) : Rat := if w then 1 / 4 else 3 / 4

/-- `P(S = s | W = w)` under the two distributions. -/
def selection₁ (_ s : Bool) : Rat := if s then 1 / 2 else 1 / 2
def selection₂ (w s : Bool) : Rat :=
  match w, s with
  | false, true => 1 / 3
  | false, false => 2 / 3
  | true, true => 1
  | true, false => 0

/-- The factorization along Figure 5. -/
def weight (covariate : Bool → Rat) (selection : Bool → Bool → Rat) (o : Outcome) : Rat :=
  covariate o.1 * treatment o.1 o.2.1 * outcome o.1 o.2.1 o.2.2.1 * selection o.1 o.2.2.2

def distribution₁ : FiniteLaw Outcome where
  atoms := outcomes
  weight := weight covariate₁ selection₁
  nonnegative := by decide +kernel

def distribution₂ : FiniteLaw Outcome where
  atoms := outcomes
  weight := weight covariate₂ selection₂
  nonnegative := by decide +kernel

def selected : Outcome → Bool := fun o => o.2.2.2
def observed : Outcome → Bool × Bool × Bool := fun o => (o.1, o.2.1, o.2.2.1)
def xVar : Outcome → Bool := fun o => o.2.1
def yVar : Outcome → Bool := fun o => o.2.2.1

/-- Each factor is a conditional distribution. -/
theorem factors_normalized :
    (∀ w, treatment w true + treatment w false = 1) ∧
      (∀ w x, outcome w x true + outcome w x false = 1) ∧
      covariate₁ true + covariate₁ false = 1 ∧ covariate₂ true + covariate₂ false = 1 ∧
      (∀ w, selection₁ w true + selection₁ w false = 1) ∧
      (∀ w, selection₂ w true + selection₂ w false = 1) := by
  decide +kernel

/-- The two weights agree on every selected outcome. -/
theorem selected_weights_eq :
    ∀ o ∈ outcomes, selected o = true → distribution₁.weight o = distribution₂.weight o := by
  decide +kernel

private theorem selected_mass_eq (e : Outcome → Bool) :
    distribution₁.mass (andEvent selected e) = distribution₂.mass (andEvent selected e) := by
  unfold FiniteLaw.mass FiniteMass.mass
  change (outcomes.map _).sum = (outcomes.map _).sum
  congr 1
  apply List.map_congr_left
  intro o member
  by_cases hs : selected o = true
  · simp only [andEvent, hs, Bool.true_and]
    rw [selected_weights_eq o member hs]
  · simp only [andEvent, Bool.eq_false_iff.mpr hs, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]

/-- The selected distributions agree. -/
theorem same_selected : SameSelectedDistribution distribution₁ distribution₂ selected observed := by
  intro f
  have whole := selected_mass_eq (fun _ => true)
  have total : andEvent selected (fun _ => true) = selected := by
    funext o
    simp [andEvent]
  rw [total] at whole
  rw [selected_mass_eq, whole]

theorem odds_ratio_first : oddsRatio distribution₁ xVar yVar (fun _ => true) = 25 / 9 := by
  decide +kernel

theorem odds_ratio_second : oddsRatio distribution₂ xVar yVar (fun _ => true) = 99 / 35 := by
  decide +kernel

/-- Definition 2 fails for Figure 5. -/
theorem not_recoverable :
    SameSelectedDistribution distribution₁ distribution₂ selected observed ∧
      oddsRatio distribution₁ xVar yVar (fun _ => true) ≠ oddsRatio distribution₂ xVar yVar (fun _ => true) := by
  refine ⟨same_selected, ?_⟩
  rw [odds_ratio_first, odds_ratio_second]
  decide +kernel

end

end OpenCausalScience.Papers.ChenPearl2013.NonRecoverable
