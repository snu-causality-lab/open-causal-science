import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedNormalizedSupport

/-! The error value from overriding one mechanism propagates through
every normalized term in which that mechanism occurs. -/

namespace CtfLean.TaggedErrorPropagation

open WorldTerms Congruence TaggedTermModels TaggedNormalizedSupport

universe u v
variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}
variable (atoms : List (TermAtom Value graph))

noncomputable def overrideWithError (labeling : Var → Bool) (changed : Var) :
    Model (Tagged atoms) Unit graph where
  mechanism x _ inputs := by
    classical
    exact if x = changed then none else mechanismFor atoms labeling x inputs

private theorem override_row_error (labeling : Var → Bool) (changed : Var) {x : Var}
    (inputs : (p : Var) → graph.parent p x → Tagged atoms p)
    (failure : x = changed ∨ ∃ p edge, inputs p edge = none) :
    (overrideWithError atoms labeling changed).mechanism x () inputs = none := by
  classical
  change (if x = changed then none else mechanismFor atoms labeling x inputs : Tagged atoms x) = none
  by_cases same : x = changed
  · exact ite_eq_left same
  · rw [ite_eq_right same]
    obtain ⟨p, edge, error⟩ := failure.resolve_left same
    exact mechanismFor_error_of_rejected_row atoms labeling inputs
      ⟨p, edge, fun q sameOutput => stamp_ne_error atoms q (labeling x) (sameOutput.symm.trans error)⟩

theorem replacement_error_of_occurrence (selected : ForcedValue Value graph)
    (labeling : Var → Bool) (changed : Var) {x : Var} (term : Term Value graph x)
    (occurs : UsesMechanism changed (replaceForced selected term)) :
    (translate atoms (replaceForced selected term)).eval (overrideWithError atoms labeling changed) () =
      none := by
  induction term with
  | constant => exact occurs.elim
  | mechanism x args ih =>
    cases chosen : selected (.mechanism x args) with
    | some a => simp [replaceForced, chosen, UsesMechanism] at occurs
    | none =>
      simp only [replaceForced, chosen, UsesMechanism] at occurs
      simp only [replaceForced, chosen, translate, Term.eval]
      apply override_row_error
      rcases occurs with same | ⟨p, edge, occurs⟩
      · exact Or.inl same.symm
      · exact Or.inr ⟨p, edge, ih p edge occurs⟩

theorem normalized_root_error_of_occurrence (selected : ForcedValue Value graph)
    (labeling : Var → Bool) (changed : Var) {x : Var}
    (args : (p : Var) → graph.parent p x → Term Value graph p)
    (occurs : UsesMechanism changed (normalizeProper selected (.mechanism x args))) :
    (translate atoms (normalizeProper selected (.mechanism x args))).eval
      (overrideWithError atoms labeling changed) () = none := by
  simp only [normalizeProper, UsesMechanism] at occurs
  simp only [normalizeProper, translate, Term.eval]
  apply override_row_error
  rcases occurs with same | ⟨p, edge, occurs⟩
  · exact Or.inl same.symm
  · exact Or.inr ⟨p, edge, replacement_error_of_occurrence atoms selected labeling changed (args p edge) occurs⟩

#print axioms replacement_error_of_occurrence
#print axioms normalized_root_error_of_occurrence

end CtfLean.TaggedErrorPropagation
