import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelContextRatios
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelRefinementProvenance

/-! When the retained quotient contains one block per variable, the
parallel response equals a single run with child-specific treatment slots. -/

namespace CtfLean.PAGParallelContextEvent

open PAGParallelAncestry PAGParallelRefinement PAGParallelQuotientSupport
open PAGParallelRefinementProvenance PAGParallelSharedBlocks PAGParallelContextRatios
open WorldTerms IntrinsicSinks FiniteExogenous KernelSemantics

variable {V : Type} {Value : V → Type} {State : Type} {graph : WorldTerms.Graph V}
variable [DecidableEq V] {k : Nat} {B : V → Type}

private theorem resolve_nontreatment (query : ParallelQuery Value k)
    (world : Fin (k + 1)) {p : V} (other : p ≠ query.treatment) :
    ∃ copy, resolveInput query.plan world p = .inr copy := by
  rw [resolveInput.eq_def]
  split
  · exact ⟨_, rfl⟩
  · rename_i a assigned
    have impossible := query.plan_treatment_only world p
    rw [assigned] at impossible
    exact (other impossible).elim
  · rename_i prior earlier _
    exact resolve_nontreatment query prior other
termination_by world.val
decreasing_by assumption

abbrev RetainedCopy (query : ParallelQuery Value k)
    (blocks : Blocks query.plan B) (possible : V → V → Prop) (copy : Copy query.plan) : Prop :=
  Walk (quotientEdge blocks possible) (commonBlock blocks copy) (commonBlock blocks (queriedCopy query))

/-- The retained representatives actually used by the prefix expression.
Each has a route to the queried copy, and a mechanism variable has at
most one block among its retained copies. -/
structure RetainedRepresentatives (query : ParallelQuery Value k)
    (blocks : Blocks query.plan B) (possible : V → V → Prop) (retained : Finset V) where
  representative : ∀ x, x ∈ retained → Available query.plan x
  retained_iff : ∀ x, x ∈ retained ↔ ∃ copy : Available query.plan x,
    RetainedCopy query blocks possible ⟨x, copy⟩
  representative_retained : ∀ x hx,
    RetainedCopy query blocks possible ⟨x, representative x hx⟩
  unique : ∀ x (a b : Available query.plan x),
    RetainedCopy query blocks possible ⟨x, a⟩ → RetainedCopy query blocks possible ⟨x, b⟩ → blocks x a = blocks x b

set_option maxHeartbeats 1200000 in
theorem single_block_parallel_outcome (query : ParallelQuery Value k)
    (blocks : Blocks query.plan B) (possible : V → V → Prop)
    (stable : StableSignatures blocks possible)
    (restricts : ∀ p x, graph.parent p x → possible p x)
    (retained : Finset V) (representatives : RetainedRepresentatives query blocks possible retained)
    (model : LocalModel Value State graph) (state : State)
    (level : V → Value query.treatment)
    (hardLabelMatches : ∀ x hx, graph.parent query.treatment x →
      level x = hardLabel query (representatives.representative x hx).val)
    (row : Valuation Value) :
    runWorld (runHard model.toModel state) query.plan query.atom.world query.outcome =
      runHard (withTreatmentSlots model query.treatment level).toModel state
        (clampOutside (· ∈ retained) row) query.outcome := by
  let clamped := clampOutside (· ∈ retained) row
  let contextual := (withTreatmentSlots model query.treatment level).toModel
  let run (x : V) := runHard contextual state clamped x
  have fits (x : V) : ∀ hx : x ∈ retained,
      (compile graph query.plan (representatives.representative x hx).val x).eval model.toModel state = run x := by
    refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction
      (C := fun x => ∀ hx : x ∈ retained,
        (compile graph query.plan (representatives.representative x hx).val x).eval model.toModel state = run x)
      x ?_
    intro child earlier inside
    let copy := representatives.representative child inside
    have retainedChild := representatives.representative_retained child inside
    change (compile graph query.plan copy.val child).eval model.toModel state = run child
    rw [compile.eq_def graph query.plan copy.val child, copy.property, Term.eval]
    have solves : run child = contextual.mechanism child state (fun p _ => run p) := by
      unfold run
      rw [runHard]
      simp only [clamped, clampOutside, inside, ite_true]
    rw [solves]
    change model.mechanism child (model.project child state) _ =
      model.mechanism child (model.project child state) _
    apply congrArg (model.mechanism child (model.project child state))
    funext p edge
    change (compile graph query.plan copy.val p).eval model.toModel state =
      @dite (Value p) (query.treatment = p) (Classical.propDecidable _)
        (fun same => same ▸ level child) (fun _ => run p)
    rw [compile_eq_resolved query.plan copy.val p]
    by_cases marked : p = query.treatment
    · subst p
      rw [treatment_resolves_to_label query copy.val]
      simp only [resolvedTerm, Term.eval]
      exact (hardLabelMatches child inside edge).symm
    · rw [dite_eq_right (Ne.symm marked)]
      obtain ⟨provided, source⟩ := resolve_nontreatment query copy.val marked
      rw [source, resolvedTerm]
      have raw : rawEdge possible ⟨p, provided⟩ ⟨child, copy⟩ := ⟨restricts p child edge, source⟩
      have retainedParent : RetainedCopy query blocks possible ⟨p, provided⟩ :=
        Walk.trans (.tail (.refl _) ⟨_, _, raw, rfl, rfl⟩) retainedChild
      have included := (representatives.retained_iff p).mpr ⟨provided, retainedParent⟩
      have same := representatives.unique p provided (representatives.representative p included)
        retainedParent (representatives.representative_retained p included)
      rw [same_block_same_compiled_term stable restricts provided _ same]
      exact earlier p (graph.parentBefore edge) included
  have receiver : RetainedCopy query blocks possible (queriedCopy query) := .refl _
  have outcomeIn : query.outcome ∈ retained :=
    (representatives.retained_iff query.outcome).mpr ⟨(queriedCopy query).2, receiver⟩
  have same := representatives.unique query.outcome (queriedCopy query).2
    (representatives.representative query.outcome outcomeIn)
    receiver (representatives.representative_retained query.outcome outcomeIn)
  have sameTerm : compile graph query.plan (Fin.last k) query.outcome =
      compile graph query.plan (representatives.representative query.outcome outcomeIn).val query.outcome :=
    same_block_same_compiled_term stable restricts (queriedCopy query).2 _ same
  change runWorld (runHard model.toModel state) query.plan (Fin.last k) query.outcome = run query.outcome
  rw [← eval_compile_eq_runWorld, sameTerm]
  exact fits query.outcome outcomeIn

#print axioms single_block_parallel_outcome

end CtfLean.PAGParallelContextEvent
