import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.SufficiencyGraph

/-! # Excluded boundary ancestry and treatment connection -/

namespace NPAdjustment.ConditionII

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion
open CtfLean.MSeparation CtfLean.MActiveWalks

variable {V : Type} {g : Diagram V} {a y : V}

theorem excluded_boundary_not_collider_eligible {n : V}
    (excluded : ExcludedBoundary g a y n) : ¬ EligibleCollider g a y n := by
  intro eligible
  obtain ⟨allowed, notRunge, p, previous, edge⟩ := excluded
  have reverse : ColliderWalk g (EligibleCollider g a y) n true p true [] :=
    (ColliderWalk.single (ok := EligibleCollider g a y) edge).reverse
  rcases previous with root | collider
  · have different : n ≠ p := fun eq => allowed.2 p root (eq.symm ▸ Ancestor.refl p)
    obtain ⟨i, o, inner, path, start, finish⟩ := simplify_collider_walk reverse different
    rw [start rfl, finish rfl] at path
    exact notRunge (.inr (.inl ⟨eligible, p, root, inner, path⟩))
  · obtain ⟨pEligible, w, wRoot, inner, suffix⟩ := collider
    have different : n ≠ w := fun eq => allowed.2 w wRoot (eq.symm ▸ Ancestor.refl w)
    have extended : ColliderWalk g (EligibleCollider g a y) n true w true (p :: inner) := by
      cases reverse with
      | single reversed => exact .prepend reversed pEligible (ColliderPath.walk suffix)
    obtain ⟨i, o, inner, path, start, finish⟩ := simplify_collider_walk extended different
    rw [start rfl, finish rfl] at path
    exact notRunge (.inr (.inl ⟨eligible, w, wRoot, inner, path⟩))

/-- Each descendant of an excluded boundary vertex is nonancestral and
treatment-connected given the eligible ancestral set. -/
theorem excluded_boundary_descendant {n v : V}
    (excluded : ExcludedBoundary g a y n) (reaches : Ancestor g.directed n v) :
    ¬ Ancestral g a y v ∧ MConnected g (AllowedAncestral g a y) a v := by
  let l := AllowedAncestral g a y
  have notEligible := excluded_boundary_not_collider_eligible excluded
  have nNotAncestor : ¬ Ancestral g a y n := fun h => notEligible ⟨excluded.1, .inl h⟩
  have vNotAncestor : ¬ Ancestral g a y v := fun h => nNotAncestor
    (h.imp (ancestor_trans reaches) (ancestor_trans reaches))
  refine ⟨vNotAncestor, ?_⟩
  have nLinked : MConnected g l a n := Classical.byContradiction
    (fun h => notEligible ⟨excluded.1, .inr h⟩)
  have noL : ¬ AncestorOfCondition g l n := by
    rintro ⟨c, inL, toC⟩
    exact nNotAncestor (inL.2.imp (ancestor_trans toC) (ancestor_trans toC))
  rcases directed_without_condition reaches noL with rfl | ⟨inner, directed⟩
  · exact nLinked
  · obtain ⟨i, o, before, earlier, _⟩ := nLinked
    have activeTurn : ActiveAt g l n o false := by
      refine ⟨fun both => Bool.noConfusion both.2, fun _ inL => nNotAncestor inL.2⟩
    have distinct : a ≠ v := by
      intro eq
      subst v
      exact vNotAncestor (.inl (.refl a))
    exact (active_walk_iff_mconnected g l a v distinct).mp
      ⟨i, true, _, earlier.join activeTurn directed⟩

/-- No excluded boundary vertex is ancestral to treatment, outcome, or
any member of the Runge adjustment set. -/
theorem no_excluded_boundary_ancestors {rank : V → Nat} (ordering : Ranking g rank)
    {n : V} (excluded : ExcludedBoundary g a y n) :
    ¬ AncestorClosure g a y (Runge g a y) n := by
  rintro ⟨v, atA | atY | inRunge, reaches⟩
  · subst v
    exact (excluded_boundary_descendant excluded reaches).1 (.inl (.refl a))
  · subst v
    exact (excluded_boundary_descendant excluded reaches).1 (.inr (.refl y))
  · obtain ⟨notAncestral, linked⟩ := excluded_boundary_descendant excluded reaches
    exact (runge_member_is_collider_eligible ordering inRunge).2.elim notAncestral
      (fun separated => separated linked)

#print axioms excluded_boundary_descendant
#print axioms no_excluded_boundary_ancestors

end NPAdjustment.ConditionII
