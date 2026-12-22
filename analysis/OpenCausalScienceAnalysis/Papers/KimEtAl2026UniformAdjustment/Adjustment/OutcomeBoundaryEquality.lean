import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.OutcomeBoundary
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.AugmentedSeparation

/-! # The outcome-boundary equality on the ancestral proper-backdoor graph -/

namespace NPAdjustment.ConditionII

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation

variable {V : Type} {g : Diagram V} {a y : V}

/-- Both directions of the general outcome-boundary equation. The right
side uses the exact parent and collider constructions in the paper. -/
theorem outcome_boundary_equality {rank : V → Nat} (ordering : Ranking g rank)
    (different : a ≠ y) {z : V → Prop}
    (allowed : ∀ v, z v → Eligible g a y v)
    (valid : MSeparated (backdoor g a (CausalRoot g a y)) z a y) (x : V) :
    let roots := CausalRoot g a y
    let h := backdoor g a roots
    let within := AncestorClosure h a y z
    let colliders := BoundaryColliders h within roots a
    (¬ roots x ∧ ∃ w, roots w ∧ augment h within w x) ↔
      ParentCore g a y x ∨ colliders x ∨ ParentsOf h colliders x := by
  let roots := CausalRoot g a y
  let h := backdoor g a roots
  let within := AncestorClosure h a y z
  let colliders := BoundaryColliders h within roots a
  have withinRoot : ∀ w, roots w → within w :=
    fun w root => ⟨y, .inr (.inl rfl), causal_root_reaches_y ordering root⟩
  constructor
  · rintro ⟨outside, w, root, adjacent⟩
    exact outcome_boundary_inclusion ordering different (augmented_characterization h)
      allowed valid root outside adjacent
  · intro belongs
    rcases belongs with parent | collider | ⟨c, collider, arrow⟩
    · obtain ⟨xAllowed, w, root, arrow⟩ := parent
      have outside : ¬ roots x := fun self => xAllowed.2 x self (.refl x)
      have xDifferent : x ≠ w := fun eq => outside (eq.symm ▸ root)
      have inside : within x := ⟨y, .inr (.inl rfl),
        ancestor_trans (.tail (.refl x) ⟨arrow, .inl xAllowed.1⟩)
          (causal_root_reaches_y ordering root)⟩
      have mark : markedEdge h x false w true := .inl ⟨rfl, rfl, arrow, .inl xAllowed.1⟩
      exact ⟨outside, w, root,
        augment_symm ⟨inside, withinRoot w root, false, true, [], .single xDifferent mark⟩⟩
    · obtain ⟨xInside, w, root, inside, path⟩ := collider
      exact ⟨xInside.2.1, w, root, augment_symm ⟨xInside.1, withinRoot w root, true, true, inside,
        collider_weaken path (fun _ h => h.1)⟩⟩
    · obtain ⟨cIn, w, root, inside, path⟩ := collider
      have cEligible := ancestral_outside_roots_eligible ordering allowed cIn
      have outside : ¬ roots x := fun isRoot => cEligible.2 x isRoot (.tail (.refl x) arrow.1)
      have different : x ≠ w := fun eq => outside (eq.symm ▸ root)
      obtain ⟨s, seed, toSeed⟩ := cIn.1
      have xIn : within x := ⟨s, seed, ancestor_trans (.tail (.refl x) arrow) toSeed⟩
      have mark : markedEdge h x false c true := .inl ⟨rfl, rfl, arrow⟩
      have walk : ColliderWalk h within x false w true (c :: inside) :=
        .prepend mark cIn.1 (collider_walk_weaken (ColliderPath.walk path) (fun _ h => h.1))
      obtain ⟨i, o, nodes, simple, _, _⟩ := simplify_collider_walk walk different
      exact ⟨outside, w, root, augment_symm ⟨xIn, withinRoot w root, i, o, nodes, simple⟩⟩

#print axioms outcome_boundary_equality

end NPAdjustment.ConditionII
