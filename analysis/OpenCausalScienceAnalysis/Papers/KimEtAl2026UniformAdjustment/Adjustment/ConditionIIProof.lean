import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.ConditionIICoreSeparation
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.AugmentedSeparation

/-! # Verified observed-graph conclusions of Lemma II -/

namespace NPAdjustment.ConditionII

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open NPAdjustment.HiddenTerminalCuts

variable {V : Type} {g : Diagram V} {a y : V}

theorem verified_condition_ii_iff_single_separation {rank : V → Nat}
    (ordering : Ranking g rank) {bound : Nat} (bounded : ∀ x, rank x ≤ bound)
    (different : a ≠ y)
    (rungeValid : MSeparated (backdoor g a (CausalRoot g a y)) (Runge g a y) a y) :
    OriginalII g a y (Runge g a y) (RungeColliders g a y) ↔
      SetSeparated g a (Difference (Runge g a y) (SSR g a y)) (SSR g a y) :=
  concrete_condition_ii_iff_single_separation ordering bounded different
    (augmented_characterization _) rungeValid

theorem verified_core_separation {rank : V → Nat} (ordering : Ranking g rank)
    {bound : Nat} (bounded : ∀ x, rank x ≤ bound) (different : a ≠ y)
    (rungeValid : MSeparated (backdoor g a (CausalRoot g a y)) (Runge g a y) a y)
    (original : OriginalII g a y (Runge g a y) (RungeColliders g a y))
    {z : V → Prop} (zAllowed : ∀ v, z v → Eligible g a y v)
    (zValid : MSeparated (backdoor g a (CausalRoot g a y)) z a y) :
    SetSeparated g a (Difference (Core g a y (Runge g a y)) z) z :=
  original_ii_core_separation ordering bounded different (augmented_characterization _)
    rungeValid original zAllowed zValid

#print axioms verified_condition_ii_iff_single_separation
#print axioms verified_core_separation

end NPAdjustment.ConditionII
