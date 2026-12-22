import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.ConditionIICoreSeparation

/-!
# Paths used in the middle deletion

When treatment is conditioned on and is internal to an active path, it
is a collider, so the path cannot use a proper-backdoor arrow removed at
treatment. Active collider ancestry to treatment also survives deletion.
Further, every parent of an included Runge collider is collider-eligible.
-/

namespace NPAdjustment.ConditionII

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion
open CtfLean.MSeparation CtfLean.MActiveWalks

variable {V : Type} {g : Diagram V} {a y : V}

def GivenTreatment (a : V) (z : V → Prop) (v : V) : Prop := v = a ∨ z v

theorem conditioned_treatment_turn_to_backdoor {roots z : V → Prop}
    (allowed : ∀ v, z v → SafeVertex g roots v)
    {v : V} {i o : Bool} (turn : ActiveAt g (GivenTreatment a z) v i o) :
    ActiveAt (backdoor g a roots) (GivenTreatment a z) v i o := by
  refine ⟨?_, turn.2⟩
  intro collider
  obtain ⟨q, member, reaches⟩ := turn.1 collider
  refine ⟨q, member, ?_⟩
  rcases member with h | inZ
  · subst q
    exact (ancestor_or_to_treatment reaches).elim id id
  · exact ancestor_to_safe_vertex reaches (allowed q inZ)

theorem internal_conditioned_treatment_heads {z : V → Prop}
    {v : V} {i o : Bool} (turn : ActiveAt g (GivenTreatment a z) v i o)
    (isA : v = a) : i = true ∧ o = true := by
  apply Classical.byContradiction
  intro no
  exact turn.2 no (.inl isA)

theorem conditioned_treatment_walk_to_backdoor {roots z : V → Prop}
    (allowed : ∀ v, z v → SafeVertex g roots v)
    {s t : V} {i o : Bool} {inside : List V}
    (walk : MixedWalk g (ActiveAt g (GivenTreatment a z)) s i t o inside)
    (start : s = a → i = true) (finish : t ≠ a) :
    MixedWalk (backdoor g a roots) (ActiveAt (backdoor g a roots) (GivenTreatment a z))
      s i t o inside := by
  induction walk with
  | edge mark =>
      refine .edge (marked_to_backdoor mark ?_ (fun _ => .inl finish))
      intro tail
      exact .inl (fun eq => Bool.noConfusion (tail.symm.trans (start eq)))
  | prepend mark turn _ ih =>
      refine .prepend (marked_to_backdoor mark ?_ ?_)
        (conditioned_treatment_turn_to_backdoor allowed turn) ?_
      · intro tail
        exact .inl (fun eq => Bool.noConfusion (tail.symm.trans (start eq)))
      · intro tail
        exact .inl (fun eq =>
          Bool.noConfusion (tail.symm.trans (internal_conditioned_treatment_heads turn eq).1))
      · exact ih (fun eq => (internal_conditioned_treatment_heads turn eq).2) finish

theorem mconnected_conditioned_treatment_iff_backdoor {roots z : V → Prop}
    (allowed : ∀ v, z v → SafeVertex g roots v) {s t : V}
    (start : s ≠ a) (finish : t ≠ a) :
    MConnected g (GivenTreatment a z) s t ↔
      MConnected (backdoor g a roots) (GivenTreatment a z) s t := by
  constructor
  · rintro ⟨i, o, inside, walk, simple⟩
    exact ⟨i, o, inside,
      conditioned_treatment_walk_to_backdoor allowed walk (fun eq => (start eq).elim) finish, simple⟩
  · rintro ⟨i, o, inside, walk, simple⟩
    exact ⟨i, o, inside, active_walk_to_original walk, simple⟩

theorem parent_of_runge_collider_is_collider_eligible {rank : V → Nat} (ordering : Ranking g rank)
    {q c : V} (collider : RungeColliders g a y c) (edge : g.directed q c) :
    EligibleCollider g a y q := by
  refine ⟨eligible_parent_of_runge_collider ordering collider edge, ?_⟩
  by_cases ancestral : Ancestral g a y q
  · exact .inl ancestral
  · apply Or.inr
    intro linked
    have childSeparated : MSeparated g (AllowedAncestral g a y) a c := by
      rcases collider.1.2 with childAnc | separated
      · exact (ancestral (childAnc.imp
          (ancestor_trans (.tail (.refl q) edge)) (ancestor_trans (.tail (.refl q) edge)))).elim
      · exact separated
    obtain ⟨i, o, inside, before, _⟩ := linked
    have last : MixedWalk g (ActiveAt g (AllowedAncestral g a y)) q false c true [] :=
      .edge (.inl ⟨rfl, rfl, edge⟩)
    have joinTurn : ActiveAt g (AllowedAncestral g a y) q o false := by
      constructor
      · intro both
        cases both.2
      · intro _ member
        exact ancestral member.2
    have combined := before.join joinTurn last
    exact childSeparated ((active_walk_iff_mconnected g _ a c collider.1.1.1.symm).mp
      ⟨i, true, _, combined⟩)

theorem runge_member_is_collider_eligible {rank : V → Nat} (ordering : Ranking g rank)
    {q : V} (runge : Runge g a y q) : EligibleCollider g a y q := by
  rcases runge with parent | collider | ⟨child, collider, arrow⟩
  · exact ⟨parent.1, .inl (parent_core_ancestral parent)⟩
  · exact collider.1
  · exact parent_of_runge_collider_is_collider_eligible ordering collider arrow

#print axioms mconnected_conditioned_treatment_iff_backdoor
#print axioms runge_member_is_collider_eligible

end NPAdjustment.ConditionII
