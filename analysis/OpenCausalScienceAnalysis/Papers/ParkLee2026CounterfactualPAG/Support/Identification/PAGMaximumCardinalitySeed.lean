import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.MaximumCardinalityOrder
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.LEGPerfectEliminationSeed
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGRanking

/-! The exact maximum-cardinality scan supplies the perfect elimination
rank used to orient the PAG's circle edges and construct a LEG seed. -/

namespace CtfLean.PAGMaximumCardinalitySeed

open BowDownward LatentProjection FiniteExogenous MaximalProjectionCompletion
open LEGRanking LEGMarkEquivalence LoyalMAGCompletion
open OrientationRuleSaturation SaturatedArrowheadCompleteness RecordedCircleOrientation
open LEGPerfectEliminationSeed PAGLoyalReversalWalk MaximumCardinalityOrder MCSChordlessPaths

variable {V : Type} {base : Diagram V}

private theorem collider_free_rank_of_dag (finite : Enumerated V) {sameSkeleton : V → V → Bool}
    {dag : Diagram V} (acyclic : Acyclic dag) (pure : ∀ x y, ¬ dag.bidirected x y)
    (same : ∀ x y, sameSkeleton x y = true ↔ GraphAdj dag x y)
    (noCollider : ∀ x y z, ¬ UnshieldedCollider dag x y z) :
    Nonempty (ColliderFreeRank (fun x y => sameSkeleton x y = true)) := by
  obtain ⟨rank, increases⟩ := finite_acyclic_has_ranking finite dag acyclic
  have direction (x y : V) (adjacent : sameSkeleton x y = true) (earlier : rank x < rank y) :
      dag.directed x y := by
    rcases (same x y).mp adjacent with outward | inward | spouses
    · exact outward
    · exact (Nat.lt_asymm earlier (increases inward)).elim
    · exact (spouses.elim (pure x y) (pure y x)).elim
  refine ⟨⟨rank, ?_, ?_⟩⟩
  · intro x y adjacent
    rcases (same x y).mp adjacent with outward | inward | spouses
    · exact Nat.ne_of_lt (increases outward)
    · exact (Nat.ne_of_lt (increases inward)).symm
    · exact (spouses.elim (pure x y) (pure y x)).elim
  · intro x y z different fromX fromZ xLower zLower
    apply (same x z).mpr
    classical
    by_contra absent
    exact noCollider x y z ⟨different, absent,
      Or.inl (direction x y fromX xLower), Or.inl (direction z y fromZ zLower)⟩

/-- The circle skeleton has the exact orientation witness required by
maximum-cardinality search. The earlier checked saturation theorem
identifies recorded circles with the true invariant-mark circles. -/
theorem circle_has_collider_free_rank (mag : BaseMAG base) (finite : Enumerated V)
    (adjacent : V → V → Bool)
    (same : ∀ x y, adjacent x y = true ↔ GraphAdj (circleSubdiagram base) x y) :
    Nonempty (ColliderFreeRank (fun x y => adjacent x y = true)) := by
  obtain ⟨marks, ran, saturated⟩ := exhaustive_orientation_run_exists finite base
  have complete := finite_MAG_exhausted_arrowhead_complete mag finite marks ran saturated
  have sound := (OrientationRuleRun.orientation_run_marks_sound mag ran).1
  have sameHeads : marks.heads = InvariantHead base :=
    funext fun x => funext fun y => propext ⟨sound x y, complete x y⟩
  have sameCircle : RecordedCircleCompletion.recordedCircleSubdiagram base marks = circleSubdiagram base := by
    unfold RecordedCircleCompletion.recordedCircleSubdiagram circleSubdiagram
      RecordedCircleCompletion.BothCircles CirclePair
    rw [sameHeads]
  obtain ⟨oriented, withMAG, pure, skeleton, _, noCollider⟩ :=
    recorded_circle_has_collider_free_DAG_orientation mag finite ran saturated
  have orientationMatches (x y : V) : adjacent x y = true ↔ GraphAdj oriented x y :=
    (same x y).trans (sameCircle ▸ skeleton x y)
  exact collider_free_rank_of_dag finite (fun {_ _} arrow => withMAG.acyclic _ _ arrow)
    pure orientationMatches noCollider

/-- Orienting later to earlier in the computed maximum-cardinality order
produces the specified no-selection PAG seed. -/
theorem maximum_cardinality_seed_is_leg {n : Nat} {base : Diagram (Fin n)} (mag : BaseMAG base)
    (adjacent : Fin n → Fin n → Bool)
    (same : ∀ x y, adjacent x y = true ↔ GraphAdj (circleSubdiagram base) x y) :
    let rank := eliminationRank adjacent
    Function.Injective rank ∧ PerfectElimination (circleSubdiagram base) rank ∧
      LoyalRepresentative base (seedOfRank base rank) := by
  let finite : Enumerated (Fin n) := ⟨List.finRange n, List.mem_finRange⟩
  obtain ⟨ranked⟩ := circle_has_collider_free_rank mag finite adjacent same
  have flip {x y} (forward : adjacent x y = true) : adjacent y x = true := by
    apply (same y x).mpr
    rcases (same x y).mp forward with outgoing | incoming | paired
    · exact Or.inr (Or.inl outgoing)
    · exact Or.inl incoming
    · exact Or.inr (Or.inr (paired.elim Or.inr Or.inl))
  obtain ⟨noRepeat, perfect⟩ := maximum_cardinality_is_perfect ranked flip
  have peo : PerfectElimination (circleSubdiagram base) (eliminationRank adjacent) := by
    intro x y z different left right smallerX smallerZ
    exact (same x z).mp (perfect different ((same x y).mpr left) ((same z y).mpr right) smallerX smallerZ)
  exact ⟨noRepeat, peo, seed_of_perfect_elimination mag finite _ noRepeat peo⟩

#print axioms circle_has_collider_free_rank
#print axioms maximum_cardinality_seed_is_leg

end CtfLean.PAGMaximumCardinalitySeed
