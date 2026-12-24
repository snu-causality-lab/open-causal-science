import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ClosestPathActivation

/-! A covered directed edge with equal spouse sets can be replaced by a
spouse in a no-selection MAG. This is the graphical step of the
observational screened-nested-equivalence lemma. -/

namespace CtfLean.CoveredMarkLegitimacy

open BowDownward LatentProjection MaximalProjectionCompletion MSeparation MActiveWalks
open LEGMarkSelection LEGMarkSchedule ClosestPathActivation

variable {V : Type} {g : Diagram V} {a b : V}

structure CoveredDirectedEdge (g : Diagram V) (a b : V) : Prop where
  arrow : g.directed a b
  parents : ∀ x, g.directed x b ↔ g.directed x a ∨ x = a
  spouses : ∀ x, Spouses g a x ↔ Spouses g b x

private theorem no_alternate_route (mag : BaseMAG g) (cover : CoveredDirectedEdge g a b) :
    ¬ Ancestor (DeleteArrow g a b) a b := by
  intro route
  cases route with
  | refl => exact mag.acyclic _ _ cover.arrow (.refl _)
  | @tail p _ before last =>
    have isNotA : p ≠ a := fun eq => last.2 ⟨eq, rfl⟩
    have repeats : g.directed p a := ((cover.parents p).mp last.1).resolve_right isNotA
    exact mag.acyclic _ _ repeats (ancestor_mono (fun {_ _} edge => edge.1) before)

private theorem tail_blocks_departure_head (mag : BaseMAG g) {p x : V}
    (arrow : g.directed p x) {endMark : Bool} (edge : markedEdge g p true x endMark) : False := by
  rcases edge with ⟨no, _, _⟩ | ⟨_, _, reverse⟩ | ⟨_, _, pair⟩
  · cases no
  · exact mag.acyclic _ _ arrow (.tail (.refl _) reverse)
  · exact (mag.ancestral _ _ pair).1 (.tail (.refl _) arrow)

private theorem last_parent_collider {s x t : V}
    {first endMark : Bool} {inside : List V}
    (path : MixedWalk g (ParentCollider g t) s first x endMark inside) (nonempty : inside ≠ []) :
    ∃ p, g.directed p t ∧ markedEdge g p true x endMark := by
  induction path with
  | edge _ => exact (nonempty rfl).elim
  | @prepend _ y _ _ _ _ _ rest _ collider suffix ih =>
    cases suffix with
    | edge edge =>
      obtain ⟨_, rfl, parent⟩ := collider
      exact ⟨y, parent, edge⟩
    | prepend _ _ _ => exact ih (by simp)

private theorem no_discriminating_prefix (mag : BaseMAG g) (cover : CoveredDirectedEdge g a b) :
    ¬ HasDiscriminatingPath g a b := by
  rintro ⟨_, _, _, _, _, _, nonempty, path⟩
  obtain ⟨p, parentB, departure⟩ := last_parent_collider path nonempty
  rcases (cover.parents p).mp parentB with parentA | eq
  · exact tail_blocks_departure_head mag parentA departure
  · subst p
    rcases departure with ⟨no, _, _⟩ | ⟨_, _, reverse⟩ | ⟨_, _, pair⟩
    · cases no
    · exact mag.acyclic _ _ reverse (.refl _)
    · exact (mag.ancestral _ _ pair).1 (.refl _)

theorem covered_mark_change_is_legitimate (mag : BaseMAG g) (covered : CoveredDirectedEdge g a b) :
    BaseMAG (markChanged g a b) ∧ MarkovEquivalent g (markChanged g a b) := by
  refine local_mark_sufficiency g a b mag covered.arrow (no_alternate_route mag covered) ?_
    (no_discriminating_prefix mag covered)
  refine ⟨fun p parents => (covered.parents p).mpr (.inl parents), ?_⟩
  intro x paired
  have mirrored : Spouses g a x := paired.elim Or.inr Or.inl
  exact .inr (((covered.spouses x).mp mirrored).elim Or.inr Or.inl)

#print axioms covered_mark_change_is_legitimate

end CtfLean.CoveredMarkLegitimacy
