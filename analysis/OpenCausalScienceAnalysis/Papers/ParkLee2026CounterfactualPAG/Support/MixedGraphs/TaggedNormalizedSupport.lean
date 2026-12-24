import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedTermModels

/-! The colors of a normalized term are exactly the colors of the
mechanism symbols still present after replacing forced subterms. -/

namespace CtfLean.TaggedNormalizedSupport

open WorldTerms Congruence TaggedTermModels

universe u v w z
variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}

/-- Whether the term contains the indicated mechanism symbol. -/
def UsesMechanism (v : Var) : {x : Var} → Term Value graph x → Prop
  | _, .constant _ _ => False
  | _, .mechanism x args => v = x ∨ ∃ p edge, UsesMechanism v (args p edge)

/-- The variables indexed by the mechanism symbols occurring in some
retained normalized equation. -/
def NormalUses (selected : ForcedValue Value graph) (v : Var) : Prop :=
  ∃ (x : Var) (args : (p : Var) → graph.parent p x → Term Value graph p) (a : Value x),
    selected (.mechanism x args) = some a ∧
    UsesMechanism v (normalizeProper selected (.mechanism x args))

theorem eval_eq_of_mechanism_agreement {Exo₁ : Type w} {Exo₂ : Type z}
    (first : Model Value Exo₁ graph) (second : Model Value Exo₂ graph)
    (state₁ : Exo₁) (state₂ : Exo₂) {x : Var} (term : Term Value graph x)
    (agree : ∀ v, UsesMechanism v term → first.mechanism v state₁ = second.mechanism v state₂) :
    term.eval first state₁ = term.eval second state₂ := by
  induction term with
  | constant => rfl
  | mechanism x args ih =>
    simp only [Term.eval]
    rw [agree x (Or.inl rfl)]
    apply congrArg (second.mechanism x state₂)
    funext p edge
    exact ih p edge (fun v used => agree v (Or.inr ⟨p, edge, used⟩))

theorem uniform_iff_mechanisms (selected : ForcedValue Value graph)
    (labeling : Var → Bool) (color : Bool) {x : Var} (term : Term Value graph x) :
    Uniform selected labeling color term ↔
      ∀ v, UsesMechanism v (replaceForced selected term) → labeling v = color := by
  induction term with
  | constant => simp [Uniform, replaceForced, UsesMechanism]
  | mechanism x args ih =>
    cases chosen : selected (.mechanism x args) with
    | some a => simp [Uniform, replaceForced, chosen, UsesMechanism]
    | none =>
      simp only [Uniform, replaceForced, chosen, reduceCtorEq, exists_false, false_or, UsesMechanism]
      constructor
      · rintro ⟨atRoot, children⟩ v (rfl | ⟨p, edge, appears⟩)
        · exact atRoot
        · exact (ih p edge).mp (children p edge) v appears
      · intro property
        refine ⟨property x (Or.inl rfl), fun p edge => (ih p edge).mpr ?_⟩
        exact fun v appears => property v (Or.inr ⟨p, edge, appears⟩)

theorem mixed_children_of_normalized_labels (selected : ForcedValue Value graph)
    (labeling : Var → Bool) {x v w : Var}
    (args : (p : Var) → graph.parent p x → Term Value graph p)
    (vOccurs : UsesMechanism v (normalizeProper selected (.mechanism x args)))
    (wOccurs : UsesMechanism w (normalizeProper selected (.mechanism x args)))
    (different : labeling v ≠ labeling w) :
    ∃ p edge, ¬ Uniform selected labeling (labeling x) (args p edge) := by
  have offColor : ∃ u, UsesMechanism u (normalizeProper selected (.mechanism x args)) ∧
      labeling u ≠ labeling x := by
    by_cases same : labeling v = labeling x
    · exact ⟨w, wOccurs, fun wSame => different (same.trans wSame.symm)⟩
    · exact ⟨v, vOccurs, same⟩
  obtain ⟨u, occurs, offColor⟩ := offColor
  change u = x ∨ ∃ p edge, UsesMechanism u (replaceForced selected (args p edge)) at occurs
  rcases occurs with rfl | ⟨p, edge, child⟩
  · exact (offColor rfl).elim
  · exact ⟨p, edge, fun uniform => offColor ((uniform_iff_mechanisms selected labeling (labeling x)
      (args p edge)).mp uniform u child)⟩

#print axioms eval_eq_of_mechanism_agreement
#print axioms uniform_iff_mechanisms
#print axioms mixed_children_of_normalized_labels

end CtfLean.TaggedNormalizedSupport
