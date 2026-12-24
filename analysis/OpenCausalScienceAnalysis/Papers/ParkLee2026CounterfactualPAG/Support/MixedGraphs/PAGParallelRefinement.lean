import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelQuotientSupport

/-! The monotone possible-parent refinement in Appendix G starts with one
block per variable. A retained split must originate in two different
hard treatment values, rather than in distinct hard-world indices. -/

namespace CtfLean.PAGParallelRefinement

open IntrinsicSinks PAGParallelAncestry PAGParallelOccurrences PAGParallelSharedBlocks
open PAGParallelQuotientSupport
open WorldTerms (Assignment WorldPlan)

universe v
variable {V : Type} {Value : V → Type v} {n k : Nat}

/-- Each round remembers its previous label and all typed possible-parent
slots. Round zero agrees within each structural variable. -/
def RoundLabel (Value : V → Type v) (possible : V → V → Prop) : Nat → V → Type v
  | 0, _ => PUnit
  | round + 1, x => RoundLabel Value possible round x ×
      ((p : V) → possible p x → Value p ⊕ RoundLabel Value possible round p)

def refinement (plan : WorldPlan Value n) (possible : V → V → Prop) :
    (round : Nat) → Blocks plan (RoundLabel Value possible round)
  | 0, _, _ => PUnit.unit
  | round + 1, x, copy =>
    (refinement plan possible round x copy,
      fun p _ => inputSignature (refinement plan possible round) copy.val p)

theorem next_agreement_iff {plan : WorldPlan Value n} {possible : V → V → Prop}
    {round : Nat} {x : V} (first second : Available plan x) :
    refinement plan possible (round + 1) x first = refinement plan possible (round + 1) x second ↔
      refinement plan possible round x first = refinement plan possible round x second ∧
      ∀ p, possible p x →
        inputSignature (refinement plan possible round) first.val p =
          inputSignature (refinement plan possible round) second.val p := by
  constructor
  · intro agree
    refine ⟨congrArg Prod.fst agree, fun p edge => ?_⟩
    exact congrFun (congrFun (congrArg Prod.snd agree) p) edge
  · rintro ⟨prior, sameInputs⟩
    exact Prod.ext prior (funext fun p => funext fun edge => sameInputs p edge)

theorem resolved_when_unassigned {plan : WorldPlan Value n} {world : Fin n} {x : V}
    (free : plan world x = .unassigned) : resolveInput plan world x = .inr ⟨world, free⟩ := by
  rw [resolveInput.eq_def]
  split <;> simp_all

theorem resolved_when_hard {plan : WorldPlan Value n} {world : Fin n} {x : V} {a : Value x}
    (fixed : plan world x = .hard a) : resolveInput plan world x = .inl a := by
  rw [resolveInput.eq_def]
  split <;> simp_all

private theorem resolve_is_copy {plan : WorldPlan Value n} {treatment : V}
    (onlyTreatment : TreatmentOnly plan treatment) (world : Fin n) {p : V} (other : p ≠ treatment) :
    ∃ copy, resolveInput plan world p = .inr copy := by
  rw [resolveInput.eq_def]
  split
  · exact ⟨_, rfl⟩
  · rename_i a assigned
    have impossible := onlyTreatment world p
    rw [assigned] at impossible
    exact (other impossible).elim
  · rename_i prior earlier _
    exact resolve_is_copy onlyTreatment prior other
termination_by world.val
decreasing_by assumption

variable [DecidableEq V] (query : ParallelQuery Value k)

/-- Read the hard treatment value of the actual world represented by a
structural copy. A natural assignment to a mediator does not change it. -/
def hardLabel (world : Fin (k + 1)) : Value query.treatment :=
  Fin.lastCases query.hardReceiving query.hardSource world

theorem treatment_resolves_to_label (world : Fin (k + 1)) :
    resolveInput query.plan world query.treatment = .inl (hardLabel query world) := by
  induction world using Fin.lastCases with
  | last => simpa only [hardLabel, Fin.lastCases_last] using resolved_when_hard (receiver_treatment query)
  | cast j => simpa only [hardLabel, Fin.lastCases_castSucc] using resolved_when_hard (source_treatment query j)

theorem same_hard_source_label_same_refinement (possible : V → V → Prop) (a b : Fin k)
    (sameValue : query.hardSource a = query.hardSource b) (round : Nat) :
    ∀ x (other : x ≠ query.treatment),
      refinement query.plan possible round x ⟨a.castSucc, source_unassigned query a other⟩ =
        refinement query.plan possible round x ⟨b.castSucc, source_unassigned query b other⟩ := by
  induction round with
  | zero => intro x other; rfl
  | succ round earlier =>
    intro x other
    apply (next_agreement_iff _ _).mpr
    refine ⟨earlier x other, fun p _ => ?_⟩
    unfold inputSignature
    by_cases treated : p = query.treatment
    · subst p
      rw [resolved_when_hard (source_treatment query a), resolved_when_hard (source_treatment query b), sameValue]
    · rw [resolved_when_unassigned (source_unassigned query a treated),
        resolved_when_unassigned (source_unassigned query b treated)]
      exact congrArg Sum.inr (earlier p treated)

/-- Trace an unequal retained block backward through differing natural
inputs until reaching two distinct hard (X) inputs at a possible child.
Every predecessor traversed in this argument is retained in the raw graph. -/
theorem retained_split_has_distinct_hard_inputs (possible : V → V → Prop)
    (queried : Copy query.plan) (round : Nat) :
    ∀ x (first second : Available query.plan x),
      Walk (rawEdge possible) ⟨x, first⟩ queried →
      Walk (rawEdge possible) ⟨x, second⟩ queried →
      refinement query.plan possible round x first ≠ refinement query.plan possible round x second →
      ∃ (y : V) (left right : Available query.plan y),
        Walk (rawEdge possible) ⟨y, left⟩ queried ∧
        Walk (rawEdge possible) ⟨y, right⟩ queried ∧ possible query.treatment y ∧
        hardLabel query left.val ≠ hardLabel query right.val := by
  classical
  induction round with
  | zero =>
    intro x first second _ _ split
    exact (split rfl).elim
  | succ round earlier =>
    intro x first second leftRoute rightRoute split
    by_cases prior : refinement query.plan possible round x first = refinement query.plan possible round x second
    · have differs : ∃ p, possible p x ∧
          inputSignature (refinement query.plan possible round) first.val p ≠
            inputSignature (refinement query.plan possible round) second.val p := by
        apply Classical.byContradiction
        intro absence
        apply split
        apply (next_agreement_iff first second).mpr
        exact ⟨prior, fun p edge => Classical.byContradiction fun unequal => absence ⟨p, edge, unequal⟩⟩
      obtain ⟨p, edge, differs⟩ := differs
      unfold inputSignature at differs
      by_cases treated : p = query.treatment
      · subst p
        rw [treatment_resolves_to_label query, treatment_resolves_to_label query] at differs
        exact ⟨x, first, second, leftRoute, rightRoute, edge, fun same => differs (congrArg Sum.inl same)⟩
      · obtain ⟨a, aEq⟩ := resolve_is_copy query.plan_treatment_only first.val treated
        obtain ⟨b, bEq⟩ := resolve_is_copy query.plan_treatment_only second.val treated
        rw [aEq, bEq] at differs
        have leftEdge : rawEdge possible ⟨p, a⟩ ⟨x, first⟩ := ⟨edge, aEq⟩
        have rightEdge : rawEdge possible ⟨p, b⟩ ⟨x, second⟩ := ⟨edge, bEq⟩
        exact earlier p a b ((Walk.tail (.refl _) leftEdge).trans leftRoute)
          ((Walk.tail (.refl _) rightEdge).trans rightRoute) (fun same => differs (congrArg Sum.inr same))
    · exact earlier x first second leftRoute rightRoute prior

#print axioms next_agreement_iff
#print axioms same_hard_source_label_same_refinement
#print axioms retained_split_has_distinct_hard_inputs

end CtfLean.PAGParallelRefinement
