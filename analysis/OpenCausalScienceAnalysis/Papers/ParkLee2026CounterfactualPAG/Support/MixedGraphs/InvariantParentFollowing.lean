import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvariantDiscriminatingPrefix

/-! Extending an invariant parent run and forcing its next parent
using common discrimination. -/

namespace CtfLean.InvariantParentFollowing

open BowDownward LatentProjection MSeparation MActiveWalks
open LEGMarkSelection LEGMarkEquivalence DiscriminatingPathTransfer
open LoyalMAGCompletion InvariantMarkBalance InvariantUnshieldedColliders
open InvariantDiscriminatingMark InvariantDiscriminatingPrefix

variable {V : Type} {base : Diagram V}

theorem InvariantParentColliderPrefix.add_final_spouse {s t p q : V} {before : List V}
    (initial : InvariantParentColliderPrefix base t s before p)
    (parent : InvariantTail base p t) (forward : InvariantHead base p q) (backward : InvariantHead base q p) :
    InvariantParentColliderPrefix base t s (before ++ [p]) q := by
  induction initial with
  | edge first => exact .prepend first parent backward (.edge forward)
  | @prepend x y inside last first existing reverse continuation ih =>
    have sameHead : (inside ++ [last]).headD q = inside.headD last := by
      cases inside <;> rfl
    exact .prepend first existing (sameHead.symm ▸ reverse) (ih parent forward backward)

theorem InvariantParentColliderPrefix.common_discriminates (baseMAG : BaseMAG base)
    {s p q t : V} {before : List V}
    (initial : InvariantParentColliderPrefix base t s (before ++ [p]) q)
    (simple : (s :: (before ++ [p, q, t])).Nodup)
    (separated : ¬ GraphAdj base s t) (final : GraphAdj base q t) :
    ∀ candidate, BaseMAG candidate → MarkovEquivalent base candidate →
      Discriminates candidate s p q t before := by
  intro candidate mag equal
  obtain ⟨first, walk, _⟩ := initial.mixed_parent_route candidate mag equal
  have skeleton := equivalent_same_skeleton baseMAG mag equal
  exact ⟨simple, fun edge => separated ((skeleton s t).mpr edge), ⟨first, true, walk⟩,
    (skeleton q t).mp final⟩

theorem invariant_parent_run_forces_next_parent (mag : BaseMAG base)
    {s p c t : V} {before : List V}
    (initial : InvariantParentColliderPrefix base t s (before ++ [p]) c)
    (simple : (s :: (before ++ [p, c, t])).Nodup)
    (separated : ¬ GraphAdj base s t) (final : GraphAdj base c t)
    (noInvariantHead : ¬ InvariantHead base t c) : InvariantTail base c t :=
  (invariant_discrimination_fixes_terminal_mark mag
    (InvariantParentColliderPrefix.common_discriminates mag initial simple separated final)).resolve_left noInvariantHead

theorem unshielded_invariant_arrival_forces_first_parent (mag : BaseMAG base)
    {s c t : V} (separate : s ≠ t) (nonadjacent : ¬ GraphAdj base s t)
    (invariantArrival : InvariantHead base s c) (terminal : GraphAdj base c t)
    (noInvariantHead : ¬ InvariantHead base t c) : InvariantTail base c t := by
  apply Classical.byContradiction
  intro noInvariantTail
  exact nonadjacent (invariant_head_followed_by_circle_shields mag separate invariantArrival
    ⟨noInvariantHead, noInvariantTail⟩ terminal)

#print axioms invariant_parent_run_forces_next_parent
#print axioms unshielded_invariant_arrival_forces_first_parent

end CtfLean.InvariantParentFollowing
