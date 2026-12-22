import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.ExcludedBoundaryFacts
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.OutcomeBoundaryEquality

/-! # The outcome separation for equivalent supersets -/

namespace NPAdjustment.ConditionII

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open NPAdjustment.HiddenTerminalCuts

variable {V : Type} {g : Diagram V} {a y : V}

theorem boundary_colliders_in_runge_if_no_excluded {rank : V → Nat} (ordering : Ranking g rank)
    {z : V → Prop} (allowed : ∀ v, z v → Eligible g a y v)
    (noExcluded : ∀ n, ExcludedBoundary g a y n →
      ¬ AncestorClosure (backdoor g a (CausalRoot g a y)) a y z n)
    {c : V} (boundary : BoundaryColliders (backdoor g a (CausalRoot g a y))
      (AncestorClosure (backdoor g a (CausalRoot g a y)) a y z) (CausalRoot g a y) a c) :
    RungeColliders g a y c := by
  apply Classical.byContradiction
  intro missing
  obtain ⟨cOutside, w, root, _, path⟩ := boundary
  obtain ⟨n, outside, nMissing, ⟨p, earlier, mark⟩, _, stopped⟩ :=
    first_omitted_collider (ColliderPath.walk path).reverse rfl rfl missing cOutside
  have eligible := ancestral_outside_roots_eligible ordering allowed outside
  have different : w ≠ n := fun eq => outside.2.1 (eq ▸ root)
  have notRunge : ¬ Runge g a y n := by
    intro inRunge
    have stronger := collider_walk_weaken (collider_walk_from_backdoor stopped)
      (fun _ hv => show EligibleCollider g a y _ from hv.2.1)
    exact nMissing ⟨runge_member_is_collider_eligible ordering inRunge, w, root,
      reverse_bidirected_collider_walk stronger different⟩
  exact noExcluded n ⟨eligible, notRunge, p,
    earlier.elim (fun eq => .inl (eq.symm ▸ root)) Or.inr, marked_from_backdoor mark⟩ outside.1

/-- With Runge's excluded-descendant connection given the adjustment set,
the manuscript's equivalent-supersets outcome separation follows for
every valid superset of that adjustment set. -/
theorem equivalent_supersets_outcome_separation {rank : V → Nat} (ordering : Ranking g rank)
    (different : a ≠ y) (causal : Ancestor g.directed a y)
    (rungeDescendant : ∀ n v, ExcludedBoundary g a y n → Ancestor g.directed n v →
      MConnected g (Runge g a y) a v)
    {z : V → Prop} (allowed : ∀ v, z v → Eligible g a y v)
    (valid : MSeparated (backdoor g a (CausalRoot g a y)) z a y)
    (contains : Subset (Runge g a y) z)
    (treatment : SetSeparated g a (Difference z (Runge g a y)) (Runge g a y)) :
    SetSeparated g y (Difference z (Runge g a y)) (GivenTreatment a (Runge g a y)) := by
  let h := backdoor g a (CausalRoot g a y)
  let r := Runge g a y
  let within := AncestorClosure h a y z
  let given := GivenTreatment a r
  have noExcluded : ∀ n, ExcludedBoundary g a y n → ¬ within n := by
    intro n excluded belongs
    obtain ⟨v, seed, reaches⟩ := belongs
    have route : Ancestor g.directed n v := backdoor_ancestor_to_original reaches
    apply no_excluded_boundary_ancestors ordering excluded
    rcases seed with atA | atY | inZ
    · exact ⟨v, .inl atA, route⟩
    · exact ⟨v, .inr (.inl atY), route⟩
    · by_cases inRunge : r v
      · exact ⟨v, .inr (.inr inRunge), route⟩
      · exact (treatment v ⟨inZ, inRunge⟩ (rungeDescendant n v excluded route)).elim
  have boundaryInRunge : ∀ w v, CausalRoot g a y w → ¬ CausalRoot g a y v →
      augment h within w v → r v := by
    intro w v root outside adj
    have located := (outcome_boundary_equality ordering different allowed valid v).mp
      ⟨outside, w, root, adj⟩
    rcases located with parent | collider | ⟨c, collider, arrow⟩
    · exact .inl parent
    · exact .inr (.inl (boundary_colliders_in_runge_if_no_excluded ordering allowed noExcluded collider))
    · exact .inr (.inr ⟨c,
        boundary_colliders_in_runge_if_no_excluded ordering allowed noExcluded collider, arrow.1⟩)
  intro q extra active
  have qAllowed := allowed q extra.1
  have yRoot := y_in_causal_roots different causal
  have qDifferent : y ≠ q := fun eq => qAllowed.2 y yRoot (eq ▸ Ancestor.refl y)
  have qNotGiven : ¬ given q := fun m => m.elim qAllowed.1 extra.2
  have yNotGiven : ¬ given y := fun m => m.elim
    (fun eq => different eq.symm) (fun belongs => (allowed y (contains belongs)).2 y yRoot (.refl y))
  have backdoorActive := (mconnected_conditioned_treatment_iff_backdoor
    (fun v hv => (allowed v (contains hv)).2) different.symm qAllowed.1).mp active
  have small := (augmented_characterization h y q given qDifferent yNotGiven qNotGiven).mp backdoorActive
  have larger : Subset (AncestorClosure h y q given) within := by
    apply ancestor_closure_lift
    intro v source
    rcases source with atY | atQ | atA | inRunge
    · exact ⟨v, .inr (.inl atY), .refl v⟩
    · exact ⟨v, .inr (.inr (atQ.symm ▸ extra.1)), .refl v⟩
    · exact ⟨v, .inl atA, .refl v⟩
    · exact ⟨v, .inr (.inr (contains inRunge)), .refl v⟩
  have cannotLeave : ∀ {v}, Reach (avoiding (augment h within) given) y v →
      CausalRoot g a y v := by
    intro v route
    induction route with
    | refl => exact yRoot
    | @step prev next _ edge ih =>
      by_cases root : CausalRoot g a y next
      · exact root
      · have forward : avoiding (augment h within) given prev next := by
          rcases edge with fwd | rev
          · exact fwd
          · exact ⟨rev.2.1, rev.1, augment_symm rev.2.2⟩
        exact (forward.2.1 (.inr (boundaryInRunge prev next ih root forward.2.2))).elim
  exact qAllowed.2 q (cannotLeave (reach_in_larger_ancestor_graph larger small)) (.refl q)

#print axioms equivalent_supersets_outcome_separation

end NPAdjustment.ConditionII
