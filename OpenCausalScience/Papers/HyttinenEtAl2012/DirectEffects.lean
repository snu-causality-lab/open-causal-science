module

public import Init.GrindInstances.Ring.Rat

/-! Hyttinen, Eberhardt and Hoyer (2012), §4.1, Eqs. (16)–(22).
https://jmlr.org/papers/volume13/hyttinen12a/hyttinen12a.pdf#page=19

The sample uses a three-vertex linear model with feedback between A and B
and both as parents of C. The inputs are exact target-to-passive effects
from three canonical singleton interventions. The result verifies the
linear equations for these effects.
-/

namespace OpenCausalScience.Papers.HyttinenEtAl2012.DirectEffects

@[expose] public section

structure Effects where
  ab : Rat
  ac : Rat
  ba : Rat
  bc : Rat
  ca : Rat
  cb : Rat
  deriving DecidableEq

/-- Within each regime, the other passive variable contributes its
experimental effect times its direct coefficient into the outcome. -/
def Satisfies (experimental direct : Effects) : Prop :=
  direct.ab + experimental.ac * direct.cb = experimental.ab ∧
  direct.ac + experimental.ab * direct.bc = experimental.ac ∧
  direct.ba + experimental.bc * direct.ca = experimental.ba ∧
  direct.bc + experimental.ba * direct.ac = experimental.bc ∧
  direct.ca + experimental.cb * direct.ba = experimental.ca ∧
  direct.cb + experimental.ca * direct.ab = experimental.cb

instance (experimental direct : Effects) : Decidable (Satisfies experimental direct) := by
  unfold Satisfies
  infer_instance

def observed : Effects := ⟨1/2, 21/40, 1/3, 23/60, 0, 0⟩

/-- Closed-form elimination of the two coupled coefficients into C in
the fixture, where intervening on C gives zero effects on A and B. -/
def solution : Effects :=
  let denominator := 1 - observed.ab * observed.ba
  ⟨observed.ab, (observed.ac - observed.ab * observed.bc) / denominator,
   observed.ba, (observed.bc - observed.ba * observed.ac) / denominator, 0, 0⟩

theorem solution_values :
    solution = (⟨1/2, 2/5, 1/3, 1/4, 0, 0⟩ : Effects) := by decide +kernel

theorem solution_satisfies : Satisfies observed solution := by decide +kernel

theorem direct_coefficients_unique (direct : Effects) (compatible : Satisfies observed direct) :
    direct = solution := by
  have ⟨hab, hac, hba, hbc, hca, hcb⟩ := compatible
  change direct.ab + (21/40 : Rat) * direct.cb = 1/2 at hab
  change direct.ac + (1/2 : Rat) * direct.bc = 21/40 at hac
  change direct.ba + (23/60 : Rat) * direct.ca = 1/3 at hba
  change direct.bc + (1/3 : Rat) * direct.ac = 23/60 at hbc
  change direct.ca + (0 : Rat) * direct.ba = 0 at hca
  change direct.cb + (0 : Rat) * direct.ab = 0 at hcb
  have fixed : direct.ab = 1/2 ∧ direct.ac = 2/5 ∧ direct.ba = 1/3 ∧
      direct.bc = 1/4 ∧ direct.ca = 0 ∧ direct.cb = 0 := by grind
  rw [solution_values]
  cases direct
  simpa only [Effects.mk.injEq] using fixed

end

end OpenCausalScience.Papers.HyttinenEtAl2012.DirectEffects
