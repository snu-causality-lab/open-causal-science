import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGMarkSelection
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteProjectionCover

/-! Substitute the source equation along a covered edge with the source
left natural. The same primitive root state gives the same response. -/

namespace CtfLean.CoveredObservationalSubstitution

open WorldTerms FiniteExogenous HiddenElimination
open BowDownward LatentProjection LEGMarkSelection FiniteProjectionCover

universe v w
variable {V Root : Type} {Value : V → Type v} {RootValue : Root → Type w}
variable {graph : Graph V}

/-- Only the parent inclusion is needed to inline the source into the
target. The original arrow certifies the source precedes the target. -/
structure CoveredParents (graph : Graph V) (a b : V) : Prop where
  edge : graph.parent a b
  retained : ∀ p, graph.parent p a → graph.parent p b

def deletedGraph (graph : Graph V) (a b : V) : Graph V where
  parent x y := graph.parent x y ∧ ¬ (x = a ∧ y = b)
  rank := graph.rank
  parentBefore edge := graph.parentBefore edge.1

def substitutedScope (scm : RootSCM Value RootValue graph) (a b : V) (root : Root) (x : V) : Prop :=
  scm.scope root x ∨ (x = b ∧ scm.scope root a)

private theorem self_parent_impossible (graph : Graph V) (x : V) : ¬ graph.parent x x :=
  fun e => Nat.lt_irrefl _ (graph.parentBefore e)

private theorem source_parent_still_at_target {a b p : V} (covered : CoveredParents graph a b)
    (edge : graph.parent p a) : (deletedGraph graph a b).parent p b :=
  ⟨covered.retained p edge, fun forbidden => self_parent_impossible graph a (forbidden.1 ▸ edge)⟩

private theorem old_parent_off_target {a b p x : V} (elsewhere : x ≠ b)
    (edge : graph.parent p x) : (deletedGraph graph a b).parent p x :=
  ⟨edge, fun cut => elsewhere cut.2⟩

private def sourceInTarget (scm : RootSCM Value RootValue graph) {a b : V}
    (covered : CoveredParents graph a b)
    (roots : (i : Subtype (fun root => substitutedScope scm a b root b)) → RootValue i.val)
    (parents : ParentValues Value (deletedGraph graph a b) b) : Value a :=
  scm.mechanism a (fun i => roots ⟨i.val, .inr ⟨rfl, i.property⟩⟩)
    (fun p edge => parents p (source_parent_still_at_target covered edge))

private noncomputable def filledParentSlots (scm : RootSCM Value RootValue graph) {a b : V}
    (covered : CoveredParents graph a b)
    (roots : (i : Subtype (fun root => substitutedScope scm a b root b)) → RootValue i.val)
    (parents : ParentValues Value (deletedGraph graph a b) b) : ParentValues Value graph b :=
  open scoped Classical in
  fun p edge =>
    if equal : p = a then
      equal.symm ▸ sourceInTarget scm covered roots parents
    else
      parents p ⟨edge, fun cut => equal cut.1⟩

/-- Delete the directed edge and use the source mechanism inside the
target equation. Root states retain their original coordinates. -/
noncomputable def substitutedSCM (scm : RootSCM Value RootValue graph) {a b : V}
    (covered : CoveredParents graph a b) : RootSCM Value RootValue (deletedGraph graph a b) where
  scope := substitutedScope scm a b
  mechanism x := by
    classical
    by_cases target : x = b
    · subst x
      exact fun roots parents => scm.mechanism b (fun i => roots ⟨i.val, .inl i.property⟩)
        (filledParentSlots scm covered roots parents)
    · exact fun roots parents => scm.mechanism x (fun i => roots ⟨i.val, .inl i.property⟩)
        (fun p edge => parents p (old_parent_off_target target edge))

theorem covered_substitution_preserves_when_source_natural (scm : RootSCM Value RootValue graph) {a b : V}
    (covered : CoveredParents graph a b) (state : RootState RootValue)
    (hard : HardIntervention Value) (sourceNatural : hard a = none) (x : V) :
    runHard (substitutedSCM scm covered).toModel state hard x = runHard scm.toModel state hard x := by
  classical
  let updated := (substitutedSCM scm covered).toModel
  change runHard updated state hard x = runHard scm.toModel state hard x
  refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction
    (C := fun y => runHard updated state hard y = runHard scm.toModel state hard y) x ?_
  intro current ih
  rw [runHard.eq_def updated state hard current, runHard.eq_def scm.toModel state hard current]
  cases fixed : hard current with
  | some value => rfl
  | none =>
    by_cases isTarget : current = b
    · subst current
      simp only [updated, RootSCM.toModel, substitutedSCM]
      apply congrArg (scm.mechanism b (fun i => state i.val))
      funext p edge
      by_cases isSource : p = a
      · subst p
        simp only [filledParentSlots, dite_eq_left rfl, sourceInTarget]
        change scm.mechanism a (fun i => state i.val) (fun p _ => runHard updated state hard p) =
          runHard scm.toModel state hard a
        rw [runHard.eq_def scm.toModel state hard a, sourceNatural]
        change scm.mechanism a (fun i => state i.val) (fun p _ => runHard updated state hard p) =
          scm.mechanism a (fun i => state i.val) (fun p _ => runHard scm.toModel state hard p)
        apply congrArg (scm.mechanism a (fun i => state i.val))
        funext p input
        exact ih p (graph.parentBefore (covered.retained p input))
      · simp only [filledParentSlots, dite_eq_right isSource]
        exact ih p (graph.parentBefore edge)
    · simp only [updated, RootSCM.toModel, substitutedSCM, dite_eq_right isTarget]
      apply congrArg (scm.mechanism current (fun i => state i.val))
      funext p edge
      exact ih p (graph.parentBefore edge)

theorem covered_substitution_preserves_observation (scm : RootSCM Value RootValue graph) {a b : V}
    (covered : CoveredParents graph a b) (state : RootState RootValue) :
    runHard (substitutedSCM scm covered).toModel state (fun _ => none) =
      runHard scm.toModel state (fun _ => none) :=
  funext (covered_substitution_preserves_when_source_natural scm covered state (fun _ => none) rfl)

/-- Directly represented primitive roots have clique-shaped child sets. -/
def RootScopesIn (scm : RootSCM Value RootValue graph) (diagram : Diagram V) : Prop :=
  ∀ root, Clique (Spouses diagram) (scm.scope root)

theorem deleted_parents_match_mark_change {diagram : Diagram V} {a b : V}
    (directedMatches : ∀ x y, graph.parent x y ↔ diagram.directed x y) (x y : V) :
    (deletedGraph graph a b).parent x y ↔ (markChanged diagram a b).directed x y :=
  and_congr (directedMatches x y) Iff.rfl

theorem substituted_root_scopes_are_cliques
    (scm : RootSCM Value RootValue graph) {diagram : Diagram V} {a b : V}
    (covered : CoveredParents graph a b)
    (valid : RootScopesIn scm diagram)
    (spouseInclusion : ∀ x, Spouses diagram a x → Spouses diagram b x) :
    RootScopesIn (substitutedSCM scm covered) (markChanged diagram a b) := by
  have retain {x y : V} (paired : Spouses diagram x y) : Spouses (markChanged diagram a b) x y :=
    paired.imp Or.inl Or.inl
  have newSpouse : Spouses (markChanged diagram a b) a b := .inl (.inr ⟨rfl, rfl⟩)
  have joins {i : Root} {x : V} (different : x ≠ b) (oldIncidence : scm.scope i x) (source : scm.scope i a) :
      Spouses (markChanged diagram a b) x b := by
    classical
    by_cases isSource : x = a
    · subst x
      exact newSpouse
    · have original : Spouses diagram a x := valid i a x (Ne.symm isSource) source oldIncidence
      exact (retain (spouseInclusion x original)).elim Or.inr Or.inl
  intro root x y different fromX fromY
  rcases fromX with directX | ⟨rfl, sourceX⟩ <;> rcases fromY with directY | ⟨rfl, sourceY⟩
  · exact retain (valid root x y different directX directY)
  · exact joins different directX sourceY
  · exact (joins different.symm directY sourceX).elim Or.inr Or.inl
  · exact (different rfl).elim

theorem substituted_roots_fit_maximal_spouse_cliques
    (scm : RootSCM Value RootValue graph) {diagram : Diagram V} {a b : V}
    (covered : CoveredParents graph a b)
    (valid : RootScopesIn scm diagram)
    (spouseInclusion : ∀ x, Spouses diagram a x → Spouses diagram b x)
    (finite : Enumerated V) :
    ∃ group : Root → MaximalClique (Spouses (markChanged diagram a b)),
      ∀ root x, (substitutedSCM scm covered).scope root x → (group root).val x := by
  have fits (root : Root) :=
    clique_maximal_extension finite (Spouses (markChanged diagram a b)) ((substitutedSCM scm covered).scope root)
      (substituted_root_scopes_are_cliques scm covered valid spouseInclusion root)
  exact ⟨fun root => Classical.choose (fits root), fun root => Classical.choose_spec (fits root)⟩

/-- The forward graphical and observational step of the legitimate
reversal proof. The intermediate graph is exactly the directed deletion
with the permitted spouse edge, and every transferred root fits a
maximal clique of that graph. -/
theorem covered_edge_observational_transfer
    (scm : RootSCM Value RootValue graph) {diagram : Diagram V} {a b : V}
    (directedMatches : ∀ x y, graph.parent x y ↔ diagram.directed x y)
    (edge : diagram.directed a b)
    (parentInclusion : ∀ p, diagram.directed p a → diagram.directed p b)
    (scope : RootScopesIn scm diagram)
    (spouseInclusion : ∀ x, Spouses diagram a x → Spouses diagram b x)
    (finite : Enumerated V) :
    ∃ newGraph : Graph V, ∃ newSCM : RootSCM Value RootValue newGraph,
      (∀ x y, newGraph.parent x y ↔ (markChanged diagram a b).directed x y) ∧
      RootScopesIn newSCM (markChanged diagram a b) ∧
      (∃ group : Root → MaximalClique (Spouses (markChanged diagram a b)),
        ∀ root x, newSCM.scope root x → (group root).val x) ∧
      ∀ state, runHard newSCM.toModel state (fun _ => none) = runHard scm.toModel state (fun _ => none) := by
  have covered : CoveredParents graph a b :=
    ⟨(directedMatches a b).mpr edge, fun p e => (directedMatches p b).mpr (parentInclusion p ((directedMatches p a).mp e))⟩
  refine ⟨deletedGraph graph a b, substitutedSCM scm covered, deleted_parents_match_mark_change directedMatches, ?_, ?_, ?_⟩
  · exact substituted_root_scopes_are_cliques scm covered scope spouseInclusion
  · exact substituted_roots_fit_maximal_spouse_cliques scm covered scope spouseInclusion finite
  · exact covered_substitution_preserves_observation scm covered

#print axioms covered_substitution_preserves_when_source_natural
#print axioms covered_substitution_preserves_observation
#print axioms covered_edge_observational_transfer

end CtfLean.CoveredObservationalSubstitution
