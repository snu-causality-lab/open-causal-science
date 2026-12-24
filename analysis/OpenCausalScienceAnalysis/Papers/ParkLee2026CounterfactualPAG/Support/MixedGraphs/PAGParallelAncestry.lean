import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.IntrinsicSinks
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedNormalizedSupport

/-! Directed mechanism ancestry in the original typed parallel response, including
the last-assignment decomposition of the possible-parent path support. -/

namespace CtfLean.PAGParallelAncestry

open WorldTerms IntrinsicSinks TaggedNormalizedSupport

universe v
variable {V : Type} {Value : V → Type v} {n k : Nat}

/-- Walk inside the specified induced vertex set. The start condition handles
zero-length walks, and the edge condition checks each later vertex. -/
def ReachWithin (parent : V → V → Prop) (allowed : V → Prop) (start stop : V) : Prop :=
  allowed start ∧ Walk (fun p x => parent p x ∧ allowed x) start stop

namespace ReachWithin

theorem refl {parent : V → V → Prop} {allowed : V → Prop} {x : V} (included : allowed x) :
    ReachWithin parent allowed x x :=
  ⟨included, .refl x⟩

theorem target {parent : V → V → Prop} {allowed : V → Prop} {x y : V}
    (path : ReachWithin parent allowed x y) : allowed y := by
  cases path.2 with
  | refl => exact path.1
  | tail _ edge => exact edge.2

theorem tail {parent : V → V → Prop} {allowed : V → Prop} {x p y : V}
    (path : ReachWithin parent allowed x p) (edge : parent p y) (included : allowed y) :
    ReachWithin parent allowed x y :=
  ⟨path.1, .tail path.2 ⟨edge, included⟩⟩

theorem weaken {parent : V → V → Prop} {allowed wider : V → Prop} {x y : V}
    (path : ReachWithin parent allowed x y) (inc : ∀ v, allowed v → wider v) :
    ReachWithin parent wider x y :=
  ⟨inc x path.1, path.2.lift (fun ⦃_ y⦄ edge => ⟨edge.1, inc y edge.2⟩)⟩

theorem trans {parent : V → V → Prop} {allowed : V → Prop} {x p y : V}
    (first : ReachWithin parent allowed x p) (second : ReachWithin parent allowed p y) :
    ReachWithin parent allowed x y :=
  ⟨first.1, first.2.trans second.2⟩

theorem cases_last {parent : V → V → Prop} {allowed : V → Prop} {x y : V}
    (path : ReachWithin parent allowed x y) :
    x = y ∨ ∃ p, parent p y ∧ ReachWithin parent allowed x p := by
  cases path.2 with
  | refl => exact .inl rfl
  | tail walk edge => exact .inr ⟨_, edge.1, ⟨path.1, walk⟩⟩

end ReachWithin

/-- In the original and source worlds the treatment is always clamped and is
the only vertex receiving a hard assignment. -/
def TreatmentOnly (plan : WorldPlan Value n) (treatment : V) : Prop :=
  ∀ world vertex,
    match plan world vertex with
    | .hard _ => vertex = treatment
    | .unassigned | .natural _ _ => vertex ≠ treatment

private theorem decreasing_world_or_parent {graph : WorldTerms.Graph V} :
    WellFounded (fun a b : Fin n × V =>
      Prod.Lex Nat.lt Nat.lt (a.1.val, graph.rank a.2) (b.1.val, graph.rank b.2)) :=
  InvImage.wf (fun a : Fin n × V => (a.1.val, graph.rank a.2))
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

/-- The name support of the actual compiled term is the directed ancestry
after deleting the one hard treatment. Natural references change the source
world without skipping a vertex on a directed path. -/
theorem compile_support_iff {graph : WorldTerms.Graph V} (plan : WorldPlan Value n)
    (treatment : V) (only : TreatmentOnly plan treatment) (source : V)
    (world : Fin n) (target : V) :
    UsesMechanism source (compile graph plan world target) ↔
      ReachWithin graph.parent (· ≠ treatment) source target := by
  suffices main : ∀ p : Fin n × V,
      UsesMechanism source (compile graph plan p.1 p.2) ↔
        ReachWithin graph.parent (· ≠ treatment) source p.2 from main (world, target)
  intro p
  refine decreasing_world_or_parent (graph := graph) |>.induction (C := fun p =>
      UsesMechanism source (compile graph plan p.1 p.2) ↔
        ReachWithin graph.parent (· ≠ treatment) source p.2) p ?_
  intro p ih
  obtain ⟨e, y⟩ := p
  dsimp only
  have allowed := only e y
  rw [compile]
  cases assigned : plan e y with
  | hard a =>
    simp only [assigned] at allowed
    change False ↔ ReachWithin graph.parent (· ≠ treatment) source y
    exact ⟨False.elim, fun path => path.target allowed⟩
  | natural earlier before =>
    exact ih (earlier, y) (Prod.Lex.left _ _ before)
  | unassigned =>
    simp only [assigned] at allowed
    change (source = y ∨ ∃ p edge, UsesMechanism source (compile graph plan e p)) ↔ _
    constructor
    · rintro (rfl | ⟨p, edge, used⟩)
      · exact ReachWithin.refl allowed
      · have smaller := ih (e, p) (Prod.Lex.right _ (graph.parentBefore edge))
        exact (smaller.mp used).tail edge allowed
    · intro path
      rcases path.cases_last with same | ⟨p, edge, before⟩
      · exact .inl same
      · have smaller := ih (e, p) (Prod.Lex.right _ (graph.parentBefore edge))
        exact .inr ⟨p, edge, smaller.mpr before⟩

/-- The manuscript target, with one indexed source for each natural reference.
The construction admits equal hard values across sources. -/
structure ParallelQuery (Value : V → Type v) (k : Nat) where
  treatment : V
  outcome : V
  distinct : outcome ≠ treatment
  sourceAt : V → Option (Fin k)
  outcomeUnassigned : sourceAt outcome = none
  hardSource : Fin k → Value treatment
  hardReceiving : Value treatment
  outcomeValue : Value outcome

namespace ParallelQuery

variable [DecidableEq V] (query : ParallelQuery Value k)

def plan : WorldPlan Value (k + 1) :=
  fun world vertex =>
    if treated : vertex = query.treatment then
      .hard (treated.symm ▸ if receiving : world.val = k then query.hardReceiving
        else query.hardSource ⟨world.val, by have := world.isLt; omega⟩)
    else if receiving : world.val = k then
      match query.sourceAt vertex with
      | none => .unassigned
      | some source => .natural source.castSucc (by
        change source.val < world.val
        exact receiving.symm ▸ source.isLt)
    else .unassigned

def atom : WorldAtom Value (k + 1) :=
  ⟨Fin.last k, query.outcome, query.outcomeValue⟩

theorem plan_treatment_only : TreatmentOnly query.plan query.treatment := by
  intro world vertex
  unfold plan
  by_cases treated : vertex = query.treatment
  · rw [dite_eq_left treated]
    exact treated
  · rw [dite_eq_right treated]
    by_cases receiving : world.val = k
    · rw [dite_eq_left receiving]
      cases query.sourceAt vertex <;> exact treated
    · rw [dite_eq_right receiving]
      exact treated

theorem receiver_outcome_unassigned :
    query.plan (Fin.last k) query.outcome = .unassigned := by
  unfold plan
  rw [dite_eq_right query.distinct, dite_eq_left (show (Fin.last k).val = k from rfl), query.outcomeUnassigned]

/-- Every selected ancestor in the one completed orientation occurs in the
original parallel term. This criterion concerns actual compiled terms. -/
theorem receiver_support_iff (graph : WorldTerms.Graph V) (source : V) :
    UsesMechanism source (compile graph query.plan query.atom.world query.outcome) ↔
      ReachWithin graph.parent (· ≠ query.treatment) source query.outcome :=
  compile_support_iff query.plan query.treatment query.plan_treatment_only source _ _

end ParallelQuery

/-- Split a walk at its last assigned vertex. This argument also applies to
possible-parent arcs, where both directions of an edge can occur. -/
theorem last_assignment_cases {parent : V → V → Prop} {allowed assigned : V → Prop} {s t : V}
    (path : ReachWithin parent allowed s t) :
    ReachWithin parent (fun v => allowed v ∧ ¬ assigned v) s t ∨
      ∃ j, assigned j ∧ ReachWithin parent allowed s j ∧
        ReachWithin parent (fun v => allowed v ∧ (¬ assigned v ∨ v = j)) j t := by
  classical
  obtain ⟨start, route⟩ := path
  induction route with
  | refl =>
    by_cases marked : assigned s
    · exact .inr ⟨s, marked, ReachWithin.refl start, ReachWithin.refl ⟨start, .inr rfl⟩⟩
    · exact .inl (ReachWithin.refl ⟨start, marked⟩)
  | @tail p t initial edge ih =>
    by_cases marked : assigned t
    · exact .inr ⟨t, marked, (show ReachWithin parent allowed s p from ⟨start, initial⟩).tail edge.1 edge.2,
          ReachWithin.refl ⟨edge.2, .inr rfl⟩⟩
    · rcases ih with omitted | ⟨j, assignedJ, before, after⟩
      · exact .inl (omitted.tail edge.1 ⟨edge.2, marked⟩)
      · exact .inr ⟨j, assignedJ, before, after.tail edge.1 ⟨edge.2, .inl marked⟩⟩

/-- The exact support union T = O ∪ ⋃(j ∈ L) I_j of the manuscript,
expressed in the graph of possible-parent arcs. -/
theorem parallel_support_union {parent : V → V → Prop} {assigned : V → Prop} {treatment s outcome : V} :
    ReachWithin parent (· ≠ treatment) s outcome ↔
      ReachWithin parent (fun v => v ≠ treatment ∧ ¬ assigned v) s outcome ∨
        ∃ j, assigned j ∧ ReachWithin parent (· ≠ treatment) s j ∧
          ReachWithin parent (fun v => v ≠ treatment ∧ (¬ assigned v ∨ v = j)) j outcome := by
  constructor
  · exact last_assignment_cases
  · rintro (withoutAssignments | ⟨j, _, source, receiver⟩)
    · exact withoutAssignments.weaken (fun _ h => h.1)
    · exact source.trans (receiver.weaken (fun _ h => h.1))

#print axioms compile_support_iff
#print axioms ParallelQuery.receiver_support_iff
#print axioms parallel_support_union

end CtfLean.PAGParallelAncestry
