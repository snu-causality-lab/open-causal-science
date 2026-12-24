import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelAncestry

/-! Lift selected actual paths into their original receiving and source
terms. A treatment child gets a distinct row for each distinct retained
treatment label. -/

namespace CtfLean.PAGParallelOccurrences

open WorldTerms Congruence IntrinsicSinks PAGParallelAncestry

universe v
variable {V : Type} {Value : V → Type v} {graph : WorldTerms.Graph V} {n k : Nat}

private theorem nest_subterm {r s t : V}
    {root : Term Value graph r} {mid : Term Value graph s} {leaf : Term Value graph t}
    (upper : Subterm root mid) (lower : Subterm mid leaf) : Subterm root leaf := by
  induction upper with
  | root => exact lower
  | argument p edge _ ih => exact .argument p edge (ih lower)

private theorem compiled_arguments (plan : WorldPlan Value n) (world : Fin n) (x : V)
    (unassigned : plan world x = .unassigned) :
    compile graph plan world x = .mechanism x (fun p _ => compile graph plan world p) := by
  rw [compile, unassigned]

private theorem walk_rank {allowed : V → Prop} {s t : V}
    (route : Walk (fun p x => graph.parent p x ∧ allowed x) s t) :
    graph.rank s ≤ graph.rank t := by
  induction route with
  | refl => exact Nat.le_refl _
  | tail _ edge ih => exact Nat.le_trans ih (Nat.le_of_lt (graph.parentBefore edge.1))

private theorem compiled_subterm_of_path (plan : WorldPlan Value n) (world : Fin n)
    {allowed : V → Prop} {s t : V} (path : ReachWithin graph.parent allowed s t)
    (unassigned : ∀ x, allowed x → x ≠ s → plan world x = .unassigned) :
    Subterm (compile graph plan world t) (compile graph plan world s) := by
  obtain ⟨_, route⟩ := path
  induction route with
  | refl => exact .root _
  | @tail p x earlier edge ih =>
    have rankIncreases := Nat.lt_of_le_of_lt (walk_rank earlier) (graph.parentBefore edge.1)
    have notStart : x ≠ s := fun same => Nat.lt_irrefl _ (same ▸ rankIncreases)
    rw [compiled_arguments plan world x (unassigned x edge.2 notStart)]
    exact .argument p edge.1 ih

variable [DecidableEq V] (query : ParallelQuery Value k)

private theorem source_not_receiver (j : Fin k) : (j.castSucc : Fin (k+1)).val ≠ k :=
  Nat.ne_of_lt j.isLt

theorem source_treatment (j : Fin k) :
    query.plan j.castSucc query.treatment = .hard (query.hardSource j) := by
  unfold ParallelQuery.plan
  rw [dite_eq_left rfl, dite_eq_right (source_not_receiver j)]
  exact congrArg (fun src : Fin k => (Assignment.hard (query.hardSource src) :
    Assignment Value j.castSucc query.treatment)) (Fin.ext rfl)

theorem source_unassigned (j : Fin k) {x : V} (notTreatment : x ≠ query.treatment) :
    query.plan j.castSucc x = .unassigned := by
  unfold ParallelQuery.plan
  rw [dite_eq_right notTreatment, dite_eq_right (source_not_receiver j)]

theorem receiver_treatment :
    query.plan (Fin.last k) query.treatment = .hard query.hardReceiving := by
  unfold ParallelQuery.plan
  rw [dite_eq_left rfl, dite_eq_left (show (Fin.last k).val = k from rfl)]

theorem receiver_unassigned {x : V} (notTreatment : x ≠ query.treatment) (free : query.sourceAt x = none) :
    query.plan (Fin.last k) x = .unassigned := by
  unfold ParallelQuery.plan
  rw [dite_eq_right notTreatment, dite_eq_left (show (Fin.last k).val = k from rfl), free]

theorem receiver_uses_source {x : V} (notTreatment : x ≠ query.treatment)
    {j : Fin k} (isSource : query.sourceAt x = some j) :
    compile graph query.plan (Fin.last k) x = compile graph query.plan j.castSucc x := by
  rw [compile.eq_def graph query.plan (Fin.last k) x]
  unfold ParallelQuery.plan
  rw [dite_eq_right notTreatment, dite_eq_left (show (Fin.last k).val = k from rfl), isSource]

/-- Ordinary receiving occurrences avoid both the treatment and all
receiving-side natural assignments along the path. -/
theorem receiving_occurrence {x : V}
    (path : ReachWithin graph.parent (fun v => v ≠ query.treatment ∧ query.sourceAt v = none) x query.outcome) :
    Subterm (compile graph query.plan (Fin.last k) query.outcome)
      (compile graph query.plan (Fin.last k) x) :=
  compiled_subterm_of_path query.plan _ path (fun _ free _ => receiver_unassigned query free.1 free.2)

/-- The source prefix of an active terminal is retained with that terminal's
actual world index. Other assigned names on the prefix stay natural there. -/
theorem active_source_occurrence {x mediator : V} {source : Fin k}
    (sourceIndex : query.sourceAt mediator = some source)
    (before : ReachWithin graph.parent (· ≠ query.treatment) x mediator)
    (after : ReachWithin graph.parent
      (fun v => v ≠ query.treatment ∧ (query.sourceAt v = none ∨ v = mediator)) mediator query.outcome) :
    Subterm (compile graph query.plan (Fin.last k) query.outcome)
      (compile graph query.plan source.castSucc x) := by
  have receiverOccurrence := compiled_subterm_of_path query.plan (Fin.last k) after
    (fun z allowed notMediator => receiver_unassigned query allowed.1 (allowed.2.resolve_right notMediator))
  rw [receiver_uses_source query after.1.1 sourceIndex] at receiverOccurrence
  have sourceOccurrence := compiled_subterm_of_path query.plan source.castSucc before
    (fun _ allowed _ => source_unassigned query source allowed)
  exact nest_subterm receiverOccurrence sourceOccurrence

/-- One actual occurrence of x has the named hard literal at its treatment
input. This is a structural property of the original whole-event term. -/
def HasTreatmentRow {x : V} (treatmentParent : graph.parent query.treatment x)
    (a : Value query.treatment) : Prop :=
  ∃ args : (p : V) → graph.parent p x → Term Value graph p,
    Subterm (compile graph query.plan (Fin.last k) query.outcome) (.mechanism x args) ∧
      args query.treatment treatmentParent = .constant query.treatment a

theorem receiving_treatment_row {x : V} (treatmentParent : graph.parent query.treatment x)
    (path : ReachWithin graph.parent (fun v => v ≠ query.treatment ∧ query.sourceAt v = none) x query.outcome) :
    HasTreatmentRow query treatmentParent query.hardReceiving := by
  have atTerm := receiving_occurrence query path
  rw [compiled_arguments query.plan _ x (receiver_unassigned query path.1.1 path.1.2)] at atTerm
  refine ⟨_, atTerm, ?_⟩
  rw [compile, receiver_treatment query]

theorem source_treatment_row {x mediator : V} {source : Fin k}
    (treatmentParent : graph.parent query.treatment x) (sourceIndex : query.sourceAt mediator = some source)
    (before : ReachWithin graph.parent (· ≠ query.treatment) x mediator)
    (after : ReachWithin graph.parent
      (fun v => v ≠ query.treatment ∧ (query.sourceAt v = none ∨ v = mediator)) mediator query.outcome) :
    HasTreatmentRow query treatmentParent (query.hardSource source) := by
  have atTerm := active_source_occurrence query sourceIndex before after
  rw [compiled_arguments query.plan _ x (source_unassigned query source before.1)] at atTerm
  refine ⟨_, atTerm, ?_⟩
  rw [compile, source_treatment query source]

theorem two_hard_labels_yield_distinct_occurrences {x : V}
    (treatmentParent : graph.parent query.treatment x) {a b : Value query.treatment}
    (different : a ≠ b) (first : HasTreatmentRow query treatmentParent a)
    (second : HasTreatmentRow query treatmentParent b) :
    ∃ (left right : (p : V) → graph.parent p x → Term Value graph p),
      Subterm (compile graph query.plan (Fin.last k) query.outcome) (.mechanism x left) ∧
      Subterm (compile graph query.plan (Fin.last k) query.outcome) (.mechanism x right) ∧ left ≠ right := by
  obtain ⟨left, leftOccurs, leftLabel⟩ := first
  obtain ⟨right, rightOccurs, rightLabel⟩ := second
  refine ⟨left, right, leftOccurs, rightOccurs, fun sameArgs => different ?_⟩
  have sameTerm := leftLabel.symm.trans
    ((congrFun (congrFun sameArgs query.treatment) treatmentParent).trans rightLabel)
  injection sameTerm

#print axioms active_source_occurrence
#print axioms receiving_treatment_row
#print axioms source_treatment_row
#print axioms two_hard_labels_yield_distinct_occurrences

end CtfLean.PAGParallelOccurrences
