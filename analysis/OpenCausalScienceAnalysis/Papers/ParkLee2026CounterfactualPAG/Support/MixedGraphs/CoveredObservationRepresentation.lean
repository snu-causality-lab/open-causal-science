import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CoveredMarkLegitimacy
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CoveredObservationalSubstitution

/-! Complete the spousified SCM by one grouped primitive root for each
maximal spouse clique and preserve its observational law. -/

namespace CtfLean.CoveredObservationRepresentation

open WorldTerms FiniteExogenous HiddenElimination
open BowDownward LatentProjection MSeparation LEGMarkSelection FiniteProjectionCover
open CoveredMarkLegitimacy CoveredObservationalSubstitution

universe v w r
variable {V Root : Type} {Value : V → Type v} {RootValue : Root → Type w}
variable {graph : Graph V}

def rootsGroupedByClique (scm : RootSCM Value RootValue graph) {spouses : Rel V}
    (group : Root → MaximalClique spouses)
    (assigned : ∀ i x, scm.scope i x → (group i).val x) :
    RootSCM Value (GroupedSlots RootValue group) graph where
  scope K x := K.val x
  mechanism x state parents :=
    scm.mechanism x (fun i => state ⟨group i.val, assigned i.val x i.property⟩ ⟨i.val, rfl⟩) parents

theorem grouped_clique_roots_preserve_hard (scm : RootSCM Value RootValue graph) {spouses : Rel V}
    (group : Root → MaximalClique spouses)
    (assigned : ∀ i x, scm.scope i x → (group i).val x)
    (state : RootState RootValue) (hard : HardIntervention Value) (x : V) :
    runHard (rootsGroupedByClique scm group assigned).toModel (groupState group state) hard x =
      runHard scm.toModel state hard x := by
  let grouped := (rootsGroupedByClique scm group assigned).toModel
  change runHard grouped (groupState group state) hard x = runHard scm.toModel state hard x
  refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction
    (C := fun y => runHard grouped (groupState group state) hard y = runHard scm.toModel state hard y) x ?_
  intro y ih
  rw [runHard.eq_def grouped (groupState group state) hard y, runHard.eq_def scm.toModel state hard y]
  cases hard y
  · change scm.mechanism y (fun i => state i.val)
      (fun p _ => runHard grouped (groupState group state) hard p) =
      scm.mechanism y (fun i => state i.val) (fun p _ => runHard scm.toModel state hard p)
    apply congrArg (scm.mechanism y (fun i => state i.val))
    funext p directed
    exact ih p (graph.parentBefore directed)
  · rfl

structure ObservationRepresentative (source : RootSCM Value RootValue graph) (target : Diagram V) where
  ranked : Graph V
  exactParents : ∀ x y, ranked.parent x y ↔ target.directed x y
  group : Root → MaximalClique (Spouses target)
  scm : RootSCM Value (GroupedSlots RootValue group) ranked
  exactScope : ∀ K x, scm.scope K x ↔ K.val x
  equalObservation : ∀ state,
    runHard scm.toModel (groupState group state) (fun _ => none) =
      runHard source.toModel state (fun _ => none)

theorem covered_edge_has_observation_representative (scm : RootSCM Value RootValue graph)
    {diagram : Diagram V} {a b : V} (mag : BaseMAG diagram) (covered : CoveredDirectedEdge diagram a b)
    (directedMatches : ∀ x y, graph.parent x y ↔ diagram.directed x y)
    (rootScopes : RootScopesIn scm diagram) (finite : Enumerated V) :
    BaseMAG (markChanged diagram a b) ∧ MarkovEquivalent diagram (markChanged diagram a b) ∧
      Nonempty (ObservationRepresentative scm (markChanged diagram a b)) := by
  obtain ⟨intermediate, equivalent⟩ := covered_mark_change_is_legitimate mag covered
  obtain ⟨ranked, substituted, exactDirected, _, ⟨group, fits⟩, observed⟩ :=
    covered_edge_observational_transfer scm directedMatches covered.arrow
      (fun p edge => (covered.parents p).mpr (.inl edge)) rootScopes
      (fun x => (covered.spouses x).mp) finite
  let final := rootsGroupedByClique substituted group fits
  refine ⟨intermediate, equivalent, ⟨ranked, exactDirected, group, final, fun _ _ => Iff.rfl, ?_⟩⟩
  intro state
  have same : runHard final.toModel (groupState group state) (fun _ => none) =
      runHard substituted.toModel state (fun _ => none) :=
    funext (grouped_clique_roots_preserve_hard substituted group fits state (fun _ => none))
  exact same.trans (observed state)

theorem observation_representative_equal_law {Weight : Type r} {source : RootSCM Value RootValue graph}
    {target : Diagram V} (final : ObservationRepresentative source target)
    (mass : EventMass (RootState RootValue) Weight) :
    pushforward (pushforward mass (groupState final.group)) (runHard final.scm.toModel · (fun _ => none)) =
      pushforward mass (runHard source.toModel · (fun _ => none)) := by
  funext event
  unfold pushforward
  apply congrArg mass
  funext state
  exact congrArg event (final.equalObservation state)

theorem observation_representative_roots_independent {Weight : Type r} [Mul Weight]
    {source : RootSCM Value RootValue graph} {target : Diagram V} (final : ObservationRepresentative source target)
    (mass : EventMass (RootState RootValue) Weight)
    (independent : ∀ left right : Root → Prop, (∀ root, left root → ¬ right root) →
      Independent mass (restrictBlock left) (restrictBlock right))
    (left right : MaximalClique (Spouses target) → Prop)
    (disjoint : ∀ clique, left clique → ¬ right clique) :
    Independent (pushforward mass (groupState final.group)) (restrictBlock left) (restrictBlock right) :=
  grouped_root_blocks_independent final.group mass independent left right disjoint

#print axioms covered_edge_has_observation_representative
#print axioms observation_representative_equal_law
#print axioms observation_representative_roots_independent

end CtfLean.CoveredObservationRepresentation
