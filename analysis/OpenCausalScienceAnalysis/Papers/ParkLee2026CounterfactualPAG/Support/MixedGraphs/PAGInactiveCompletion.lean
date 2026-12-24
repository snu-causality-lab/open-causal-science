import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGCoverMembers
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CoveredActualObservationModels
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGRanking


/-! Inactive parent slots extend a direct SCM along diagram inclusion.
The coupled hard responses, and therefore all original worlds, agree. -/

namespace CtfLean.PAGInactiveCompletion

open WorldTerms HiddenElimination FiniteExogenous
open BowDownward LatentProjection FiniteProjectionCover LEGRanking MaximalProjectionCompletion
open CoveredActualObservationModels CoveredObservationalSubstitution

universe v w
variable {V : Type} {Value : V → Type v} {Weight : Type w}
variable [Zero Weight] [One Weight] [Add Weight] [LE Weight] [Mul Weight]
variable {source target : Diagram V}

def worldProbability (model : FiniteDirectSCM Value Weight source)
    {n : Nat} (plan : WorldPlan Value n) (atoms : List (WorldAtom Value n)) : Weight :=
  model.law.mass (fun state => worldEventHolds (runWorld (runHard model.scm.toModel state) plan) atoms)

/-- A larger acyclic diagram admits every finite model of its subdiagram,
with all original counterfactual responses and the law preserved. -/
theorem inactive_parent_extension (original : FiniteDirectSCM Value Weight source)
    (included : Includes source target) (finite : Enumerated V) (acyclic : Acyclic target) :
    ∃ extended : FiniteDirectSCM Value Weight target,
      observedTable extended = observedTable original ∧
      ∀ (n : Nat) (plan : WorldPlan Value n) (atoms : List (WorldAtom Value n)),
        worldProbability extended plan atoms = worldProbability original plan atoms := by
  obtain ⟨rank, increases⟩ := finite_acyclic_has_ranking finite target acyclic
  let graph : Graph V := ⟨target.directed, rank, fun {_ _} edge => increases edge⟩
  have parents (p x : V) (edge : original.graph.parent p x) : graph.parent p x :=
    included.1 ((original.exactParent p x).mp edge)
  let scm : RootSCM Value original.RootValue graph :=
    ⟨original.scm.scope, fun x roots arguments =>
      original.scm.mechanism x roots (fun p edge => arguments p (parents p x edge))⟩
  have scopes : RootScopesIn scm target := by
    intro root x y different xScope yScope
    exact (original.scopesCompatible root x y different xScope yScope).elim
      (fun edge => .inl (included.2 edge)) (fun edge => .inr (included.2 edge))
  let extended : FiniteDirectSCM Value Weight target :=
    ⟨original.Root, original.RootValue, graph, scm, fun _ _ => Iff.rfl, scopes,
      original.finiteRoots, original.finiteRootValues, original.defaultRootValues,
      original.law, original.independent⟩
  have responses (state : RootState original.RootValue) (hard : HardIntervention Value) (x : V) :
      runHard scm.toModel state hard x = runHard original.scm.toModel state hard x := by
    refine (InvImage.wf original.graph.rank Nat.lt_wfRel.wf).induction
      (C := fun y => runHard scm.toModel state hard y = runHard original.scm.toModel state hard y) x ?_
    intro y ih
    rw [runHard.eq_def scm.toModel state hard y, runHard.eq_def original.scm.toModel state hard y]
    cases hard y
    · change original.scm.mechanism y (fun i => state i.val)
        (fun p _ => runHard scm.toModel state hard p) =
        original.scm.mechanism y (fun i => state i.val)
          (fun p _ => runHard original.scm.toModel state hard p)
      apply congrArg (original.scm.mechanism y (fun i => state i.val))
      funext p edge
      exact ih p (original.graph.parentBefore edge)
    · rfl
  refine ⟨extended, ?_, ?_⟩
  · funext cell
    change original.law.mass (fun state => runHard scm.toModel state (fun _ => none) = cell) =
      original.law.mass (fun state => runHard original.scm.toModel state (fun _ => none) = cell)
    apply congrArg original.law.mass
    funext state
    rw [funext (responses state (fun _ => none))]
  · intro n plan atoms
    change original.law.mass (fun state => worldEventHolds (runWorld (runHard scm.toModel state) plan) atoms) =
      original.law.mass (fun state => worldEventHolds (runWorld (runHard original.scm.toModel state) plan) atoms)
    apply congrArg original.law.mass
    funext state
    exact propext (hard_response_agreement_implies_event_agreement _ _ (responses state) plan atoms)

#print axioms inactive_parent_extension

end CtfLean.PAGInactiveCompletion
