module
public import OpenCausalScience.Probability.FiniteSummation

/-! Duarte and Solus (JRSS B, 2026), Section 3.1, Equations (6) and (8).
https://doi.org/10.1093/jrsssb/qkaf059 -/

namespace OpenCausalScience.Papers.DuarteSolus2026.StageConditionals

open Probability.FiniteSummation

@[expose] public section

variable {X S : Type}

/-- The state list and conditional kernel at one position in the ordering. -/
structure Level (X : Type) where
  states : List X
  kernel : List X → X → Rat

/-- The sum of products of conditional masses over all continuations. -/
def remainingMass (history : List X) : List (Level X) → Rat
  | [] => 1
  | level :: rest => sumOver level.states (fun x =>
    level.kernel history x * remainingMass (history ++ [x]) rest)

theorem remaining_mass_eq_one (history : List X) (remaining : List (Level X))
    (normalized : ∀ level ∈ remaining, ∀ h, sumOver level.states (level.kernel h) = 1) :
    remainingMass history remaining = 1 := by
  induction remaining generalizing history with
  | nil => rfl
  | cons level rest ih =>
    change sumOver level.states (fun x =>
      level.kernel history x * remainingMass (history ++ [x]) rest) = 1
    rw [sum_congr _ _ (level.kernel history) (by
      intro x _
      rw [ih (history ++ [x]) (fun l hl => normalized l (List.mem_cons_of_mem level hl)),
        Rat.mul_one])]
    exact normalized level List.mem_cons_self history

variable (prefixMass : List X → Rat) (stageOf : List X → S) (stageKernel : S → X → Rat)
variable (later : List (Level X)) (states : List X)

def prefixAndNext (history : List X) (x : X) : Rat :=
  prefixMass history * stageKernel (stageOf history) x * remainingMass (history ++ [x]) later

def nextConditional (history : List X) (x : X) : Rat :=
  prefixAndNext prefixMass stageOf stageKernel later history x /
    sumOver states (prefixAndNext prefixMass stageOf stageKernel later history)

/-- Marginalizing the later variables in the path factorization leaves the
conditional distribution attached to the prefix's stage. -/
theorem next_conditional_eq_stage_kernel (history : List X) (x : X)
    (normalizedStage : sumOver states (stageKernel (stageOf history)) = 1)
    (normalizedLater : ∀ level ∈ later, ∀ h, sumOver level.states (level.kernel h) = 1)
    (supported : prefixMass history ≠ 0) :
    nextConditional prefixMass stageOf stageKernel later states history x =
      stageKernel (stageOf history) x := by
  unfold nextConditional prefixAndNext
  simp only [remaining_mass_eq_one _ later normalizedLater, Rat.mul_one, sum_mul_left,
    normalizedStage]
  rw [Rat.mul_comm (prefixMass history), Rat.mul_div_cancel supported]

/-- Two supported prefixes in the same stage have the same conditional law
for the next variable, as used in the stage-specific CSI in Equation (6). -/
theorem same_stage_conditional (first second : List X) (x : X)
    (sameStage : stageOf first = stageOf second)
    (normalizedStage : ∀ s, sumOver states (stageKernel s) = 1)
    (normalizedLater : ∀ level ∈ later, ∀ h, sumOver level.states (level.kernel h) = 1)
    (firstSupported : prefixMass first ≠ 0) (secondSupported : prefixMass second ≠ 0) :
    nextConditional prefixMass stageOf stageKernel later states first x =
      nextConditional prefixMass stageOf stageKernel later states second x := by
  rw [next_conditional_eq_stage_kernel _ _ _ _ _ first x
      (normalizedStage _) normalizedLater firstSupported,
    next_conditional_eq_stage_kernel _ _ _ _ _ second x
      (normalizedStage _) normalizedLater secondSupported, sameStage]

end
end OpenCausalScience.Papers.DuarteSolus2026.StageConditionals
