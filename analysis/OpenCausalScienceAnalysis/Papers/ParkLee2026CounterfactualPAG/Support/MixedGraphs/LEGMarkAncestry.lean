import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGMarkSelection

/-! The ancestral and directed-path part of the Zhang–Spirtes local
mark-change criterion. -/

namespace CtfLean.LEGMarkAncestry

open BowDownward LatentProjection MaximalProjectionCompletion MSeparation LEGMarkSelection

variable {V : Type} {g : Diagram V} {a b : V}

theorem markChanged_acyclic (oldAcyclic : Acyclic g) : Acyclic (markChanged g a b) :=
  fun {_ _} edge backwards => oldAcyclic edge.1
    (ancestor_mono (r := DeleteArrow g a b) (fun {_ _} step => step.1) backwards)

theorem markChanged_ancestral (oldMAG : BaseMAG g) (arrow : g.directed a b)
    (noAlternative : ¬ Ancestor (DeleteArrow g a b) a b) :
    ∀ x y, Spouses (markChanged g a b) x y →
      ¬ Ancestor (markChanged g a b).directed x y ∧
      ¬ Ancestor (markChanged g a b).directed y x := by
  intro x y newSpouse
  have preserveAbsence {u v : V} (old : ¬ Ancestor g.directed u v) :
      ¬ Ancestor (DeleteArrow g a b) u v :=
    fun path => old (ancestor_mono (r := DeleteArrow g a b) (fun {_ _} step => step.1) path)
  have noReverse : ¬ Ancestor (DeleteArrow g a b) b a :=
    preserveAbsence (oldMAG.acyclic a b arrow)
  rcases newSpouse with (original | ⟨rfl, rfl⟩) | (original | ⟨rfl, rfl⟩)
  · have before := oldMAG.ancestral x y (Or.inl original)
    exact ⟨preserveAbsence before.1, preserveAbsence before.2⟩
  · exact ⟨noAlternative, noReverse⟩
  · have before := oldMAG.ancestral x y (Or.inr original)
    exact ⟨preserveAbsence before.1, preserveAbsence before.2⟩
  · exact ⟨noReverse, noAlternative⟩

private theorem last_arrow {edges : Rel V} {x y : V}
    (path : Ancestor edges x y) (distinct : x ≠ y) :
    ∃ before, Ancestor edges x before ∧ edges before y := by
  cases path with
  | refl => exact (distinct rfl).elim
  | tail before edge => exact ⟨_, before, edge⟩

/-- Parents of the changed tail can bypass the removed arrow. Consequently
only `a` can lose descendants under the mark change. -/
theorem ancestry_preserved_off_tail (acyclic : Acyclic g) (parents : ParentsAndSpouses g a b)
    {x z : V} (other : x ≠ a) (before : Ancestor g.directed x z) :
    Ancestor (markChanged g a b).directed x z := by
  classical
  induction before with
  | refl => exact .refl _
  | @tail p q _ edge ih =>
    by_cases removed : p = a ∧ q = b
    · obtain ⟨rfl, rfl⟩ := removed
      obtain ⟨t, start, enters⟩ := last_arrow ih other
      have bypass := parents.parent t enters.1
      have notTail : t ≠ p := by
        rintro rfl
        exact acyclic enters.1 (.refl _)
      exact .tail start ⟨bypass, fun eq => notTail eq.1⟩
    · exact .tail ih ⟨edge, removed⟩

theorem tail_ancestry_cases {z : V} (before : Ancestor g.directed a z) :
    Ancestor (markChanged g a b).directed a z ∨
      Ancestor (markChanged g a b).directed b z := by
  classical
  induction before with
  | refl => exact Or.inl (.refl _)
  | @tail p q _ edge ih =>
    by_cases removed : p = a ∧ q = b
    · obtain ⟨_, rfl⟩ := removed
      exact Or.inr (.refl _)
    · exact ih.imp (fun route => .tail route ⟨edge, removed⟩)
        (fun route => .tail route ⟨edge, removed⟩)

/-- If the removed arrow opened a collider at the tail, the head remains
an ancestor of conditioning. This is the remaining nontrivial activation
case for a direct walk proof of local sufficiency. -/
theorem head_open_if_tail_loses_activation {condition : V → Prop}
    (old : AncestorOfCondition g condition a)
    (lost : ¬ AncestorOfCondition (markChanged g a b) condition a) :
    AncestorOfCondition (markChanged g a b) condition b := by
  obtain ⟨z, inCondition, path⟩ := old
  rcases tail_ancestry_cases (b := b) path with retained | bypassed
  · exact (lost ⟨z, inCondition, retained⟩).elim
  · exact ⟨z, inCondition, bypassed⟩

#print axioms markChanged_ancestral
#print axioms ancestry_preserved_off_tail
#print axioms head_open_if_tail_loses_activation

end CtfLean.LEGMarkAncestry
