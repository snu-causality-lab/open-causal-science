import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvariantDiscriminatingMark

/-! Shared collider-parent prefixes used to rule out invariant heads
into the parents on the reversed discriminating support path. -/

namespace CtfLean.InvariantDiscriminatingPrefix

open BowDownward LatentProjection MSeparation MActiveWalks
open LEGMarkSelection LEGMarkEquivalence DiscriminatingPathTransfer
open LoyalMAGCompletion InvariantMarkBalance InvariantUnshieldedColliders
open InvariantDiscriminatingMark

variable {V : Type} {base : Diagram V}

inductive InvariantParentColliderPrefix (base : Diagram V) (target : V) : V → List V → V → Prop
  | edge : InvariantHead base x y → InvariantParentColliderPrefix base target x [] y
  | prepend : InvariantHead base x y → InvariantTail base y target →
      InvariantHead base (inside.headD z) y → InvariantParentColliderPrefix base target y inside z →
      InvariantParentColliderPrefix base target x (y :: inside) z

private theorem marked_arrival {g : Diagram V} {x y : V} (mag : BaseMAG g) (head : HeadInto g x y) :
    ∃ mark, markedEdge g x mark y true ∧ (HeadInto g y x → mark = true) := by
  rcases head with direct | pair
  · refine ⟨false, .inl ⟨rfl, rfl, direct⟩, ?_⟩
    intro back
    rcases back with reverse | pair
    · exact (mag.acyclic _ _ direct (.tail (.refl _) reverse)).elim
    · exact ((mag.ancestral _ _ pair).2 (.tail (.refl _) direct)).elim
  · exact ⟨true, .inr (.inr ⟨rfl, rfl, pair⟩), fun _ => rfl⟩

theorem InvariantParentColliderPrefix.mixed_parent_route {s t x : V} {prior : List V}
    (initialPath : InvariantParentColliderPrefix base t s prior x)
    (candidate : Diagram V) (mag : BaseMAG candidate) (equal : MarkovEquivalent base candidate) :
    ∃ start, MixedWalk candidate (ParentCollider candidate t) s start x true prior ∧
      (HeadInto candidate (prior.headD x) s → start = true) := by
  induction initialPath with
  | edge goes =>
    obtain ⟨mark, edge, exactDir⟩ := marked_arrival mag (goes candidate mag equal)
    exact ⟨mark, .edge edge, exactDir⟩
  | prepend head parent reverse _ ih =>
    obtain ⟨mark, edge, exactDir⟩ := marked_arrival mag (head candidate mag equal)
    obtain ⟨start, tail, keeps⟩ := ih
    have trueAtStart := keeps (reverse candidate mag equal)
    subst start
    exact ⟨mark, .prepend edge ⟨rfl, rfl, parent candidate mag equal⟩ tail, exactDir⟩

/-- If the collider can follow an invariant parent-collider prefix, an
invariant head into its predecessor would force its circle mark on the
last edge to be invariant by R4. -/
theorem circle_terminal_forbids_head_into_parent (baseMAG : BaseMAG base)
    {s q z t : V} {before : List V}
    (initialPath : InvariantParentColliderPrefix base t s before q) (parent : InvariantTail base q t)
    (simple : (s :: (before ++ [q, z, t])).Nodup)
    (sourceNonadjacent : ¬ GraphAdj base s t) (terminalAdj : GraphAdj base z t)
    (atZ : CircleAt base z t) : ¬ InvariantHead base z q := by
  intro head
  have common (candidate : Diagram V) (mag : BaseMAG candidate) (equivalent : MarkovEquivalent base candidate) :
      Discriminates candidate s q z t before := by
    obtain ⟨start, initial, _⟩ := initialPath.mixed_parent_route candidate mag equivalent
    obtain ⟨stop, final, _⟩ := marked_arrival mag (head candidate mag equivalent)
    have there := MixedWalk.join initial
      (show ParentCollider candidate t q true true from ⟨rfl, rfl, parent candidate mag equivalent⟩)
      (.edge (ScoredActiveSplices.flip_marked_edge final))
    have skeleton := equivalent_same_skeleton baseMAG mag equivalent
    exact ⟨simple, fun e => sourceNonadjacent ((skeleton s t).mpr e),
      ⟨start, stop, there⟩, (skeleton z t).mp terminalAdj⟩
  exact (invariant_discrimination_fixes_terminal_mark baseMAG common).elim atZ.1 atZ.2

#print axioms circle_terminal_forbids_head_into_parent

end CtfLean.InvariantDiscriminatingPrefix
