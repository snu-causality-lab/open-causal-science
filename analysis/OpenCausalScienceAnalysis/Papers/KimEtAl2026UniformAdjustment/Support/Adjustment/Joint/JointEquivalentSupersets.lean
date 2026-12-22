import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointExcludedBoundary

namespace NPAdjustment.JointEquivalentSupersets

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open NPAdjustment.ConditionII NPAdjustment.HiddenTerminalCuts NPAdjustment.SetEndpointAugmentation
open NPAdjustment.JointOutcomeBoundary NPAdjustment.JointAdjustmentCandidates
open NPAdjustment.JointBoundaryPaths NPAdjustment.JointExcludedBoundary

variable {V : Type}

theorem excluded_absent_from_superset_closure {g : Diagram V} {sources selected : V → Prop}
    {target n : V} (irrefl : ∀ v, ¬ g.directed v v) (different : ¬ sources target)
    (targetRoot : roots g sources target target) (adjusts : valid g sources target selected)
    (separatedExtra : ∀ v, selected v → ¬ runge g sources target v →
      separated (properBackdoor g sources target) sources v (runge g sources target))
    (node : excluded g sources target n) :
    ¬ closure (properBackdoor g sources target) sources target selected n := by
  rintro ⟨v, seed | seed | seed, route⟩
  · exact descendant_of_excluded_not_ancestral irrefl different targetRoot adjusts node route
      ⟨v, .inl seed, .refl _⟩
  · exact descendant_of_excluded_not_ancestral irrefl different targetRoot adjusts node route
      ⟨v, .inr (.inl seed), .refl _⟩
  · by_cases inO : runge g sources target v
    · exact excluded_descendant_cannot_be_in_runge irrefl different targetRoot adjusts node route inO
    · exact descendant_of_excluded_connected irrefl different targetRoot adjusts node route
        (separatedExtra v seed inO)

/-- Every outcome boundary of a valid superset with the same joint propensity
lies inside the candidate. -/
theorem superset_boundary_subset_runge {g : Diagram V} {sources selected : V → Prop}
    {target : V} (irrefl : ∀ v, ¬ g.directed v v) (different : ¬ sources target)
    (targetRoot : roots g sources target target) (adjusts : valid g sources target selected)
    (separatedExtra : ∀ v, selected v → ¬ runge g sources target v →
      separated (properBackdoor g sources target) sources v (runge g sources target)) :
    let h := properBackdoor g sources target
    Subset (boundary h (closure h sources target selected) (roots g sources target))
      (runge g sources target) := by
  let h := properBackdoor g sources target
  let within := closure h sources target selected
  let causal := roots g sources target
  let cs := colliders h within causal sources
  have colliderIncluded : Subset cs (rungeColliders g sources target) := by
    rintro x ⟨xOutside, w, wRoot, inside, path⟩
    rcases collider_path_retained_or_excluded irrefl different targetRoot adjusts wRoot path xOutside with
        ⟨collider, _⟩ | ⟨n, _, nOutside, excludedN, _⟩
    · exact collider
    · exact (excluded_absent_from_superset_closure irrefl different targetRoot adjusts
        separatedExtra excludedN nOutside.1).elim
  dsimp only
  intro x member
  apply (runge_iff_parent_or_collider irrefl different targetRoot adjusts).mpr
  rcases boundary_inclusion irrefl different targetRoot adjusts member with
      parent | collider | ⟨u, atU, arrow⟩
  · exact .inl parent
  · exact .inr (.inl (colliderIncluded collider))
  · exact .inr (.inr ⟨u, colliderIncluded atU, arrow⟩)

/-- The outcome-separation half of equivalent supersets, in the common
proper back-door graph. -/
theorem equivalent_superset_outcome_separated {g : Diagram V} {sources selected : V → Prop}
    {target : V} (irrefl : ∀ v, ¬ g.directed v v) (different : ¬ sources target)
    (targetRoot : roots g sources target target) (adjusts : valid g sources target selected)
    (contains : Subset (runge g sources target) selected)
    (separatedExtra : ∀ v, selected v → ¬ runge g sources target v →
      separated (properBackdoor g sources target) sources v (runge g sources target)) :
    ∀ v, selected v → ¬ runge g sources target v →
      MSeparated (properBackdoor g sources target) (Union sources (runge g sources target)) target v := by
  let h := properBackdoor g sources target
  let within := closure h sources target selected
  let causal := roots g sources target
  let o := runge g sources target
  let cond := Union sources o
  have included := superset_boundary_subset_runge irrefl different targetRoot adjusts separatedExtra
  intro v selectedV notO connects
  have vAllowed := adjusts.1 selectedV
  have vNotRoot : ¬ causal v := fun root => root_outside_allowed root vAllowed
  have ne : target ≠ v := fun same => vNotRoot (same ▸ targetRoot)
  have vOutside : ¬ cond v := fun hv => hv.elim (fun source => source_outside_allowed source vAllowed) notO
  have yOutside : ¬ cond target := fun hy => hy.elim different
    (fun inO => root_outside_allowed targetRoot (adjusts.1 (contains inO)))
  have sub : Subset (AncestorClosure h target v cond) within := by
    rintro x ⟨u, seed | seed | seed, route⟩
    · exact ⟨u, .inr (.inl seed), route⟩
    · exact ⟨u, .inr (.inr (seed.symm ▸ selectedV)), route⟩
    · rcases seed with fromSource | fromO
      · exact ⟨u, .inl fromSource, route⟩
      · exact ⟨u, .inr (.inr (contains fromO)), route⟩
  have route : Reach (avoiding (augment h within) o) target v := by
    apply Reach.inclusion _ ((augmented_characterization h target v cond ne yOutside vOutside).mp connects)
    rintro x u ⟨hx, hu, edge⟩
    exact ⟨fun member => hx (.inr member), fun member => hu (.inr member), augment_mono sub edge⟩
  exact reach_stays_outside_boundary included vNotRoot route.reverse targetRoot

end NPAdjustment.JointEquivalentSupersets

#print axioms NPAdjustment.JointEquivalentSupersets.equivalent_superset_outcome_separated
