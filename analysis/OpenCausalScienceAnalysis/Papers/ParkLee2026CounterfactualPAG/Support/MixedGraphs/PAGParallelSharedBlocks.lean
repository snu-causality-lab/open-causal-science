import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelOccurrences

/-! Quotienting structural copies by a stable common signature preserves
their exact typed terms in every directed completion. -/

namespace CtfLean.PAGParallelSharedBlocks

open WorldTerms Congruence IntrinsicSinks PAGParallelAncestry PAGParallelOccurrences

universe v b
variable {V : Type} {Value : V → Type v} {n k : Nat}
variable {graph : WorldTerms.Graph V}

abbrev Available (plan : WorldPlan Value n) (x : V) := {w : Fin n // plan w x = .unassigned}

/-- Follow same-variable natural references to the hard literal or the
structural copy that actually supplies a typed parent slot. -/
def resolveInput (plan : WorldPlan Value n) (world : Fin n) (x : V) :
    Value x ⊕ Available plan x :=
  match assigned : plan world x with
  | .unassigned => .inr ⟨world, assigned⟩
  | .hard value => .inl value
  | .natural earlier _ => resolveInput plan earlier x
termination_by world.val
decreasing_by assumption

def resolvedTerm (plan : WorldPlan Value n) (x : V) : Value x ⊕ Available plan x → Term Value graph x
  | .inl value => .constant x value
  | .inr copy => compile graph plan copy.val x

theorem compile_eq_resolved (plan : WorldPlan Value n) (world : Fin n) (x : V) :
    compile graph plan world x = resolvedTerm plan x (resolveInput plan world x) := by
  rw [resolveInput.eq_def]
  split
  · rfl
  · rename_i value assigned
    rw [compile, assigned]
    rfl
  · rename_i earlier prior assigned
    rw [compile, assigned]
    exact compile_eq_resolved plan earlier x
termination_by world.val
decreasing_by assumption

/-- Use typed blocks, so every block carries one structural variable. -/
abbrev Blocks (plan : WorldPlan Value n) (B : V → Type b) :=
  (x : V) → Available plan x → B x

def inputSignature {plan : WorldPlan Value n} {B : V → Type b} (blocks : Blocks plan B)
    (world : Fin n) (x : V) : Value x ⊕ B x :=
  match resolveInput plan world x with
  | .inl value => .inl value
  | .inr copy => .inr (blocks x copy)

def StableSignatures {plan : WorldPlan Value n} {B : V → Type b} (blocks : Blocks plan B)
    (possible : V → V → Prop) : Prop :=
  ∀ x (first second : Available plan x), blocks x first = blocks x second →
    ∀ p, possible p x → inputSignature blocks first.val p = inputSignature blocks second.val p

/-- A common block of the possible-parent partition never splits when
parent slots are restricted to the actual completed directed graph. -/
theorem same_block_same_compiled_term {plan : WorldPlan Value n} {B : V → Type b}
    {blocks : Blocks plan B} {possible : V → V → Prop}
    (stable : StableSignatures blocks possible) (restricts : ∀ p x, graph.parent p x → possible p x)
    {x : V} (first second : Available plan x) (same : blocks x first = blocks x second) :
    compile graph plan first.val x = compile graph plan second.val x := by
  refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction (C := fun x =>
    ∀ first second : Available plan x, blocks x first = blocks x second →
      compile graph plan first.val x = compile graph plan second.val x) x ?_ first second same
  intro x ih left right same
  rw [compile.eq_def graph plan left.val x, compile.eq_def graph plan right.val x, left.property, right.property]
  apply congrArg (Term.mechanism x)
  funext p edge
  have signatures := stable x left right same p (restricts p x edge)
  rw [compile_eq_resolved plan left.val p, compile_eq_resolved plan right.val p]
  unfold inputSignature at signatures
  cases firstInput : resolveInput plan left.val p with
  | inl a =>
    cases secondInput : resolveInput plan right.val p with
    | inl b =>
      simp only [firstInput, secondInput, Sum.inl.injEq] at signatures
      exact congrArg (Term.constant p) signatures
    | inr _ =>
      simp only [firstInput, secondInput, reduceCtorEq] at signatures
  | inr a =>
    cases secondInput : resolveInput plan right.val p with
    | inl _ =>
      simp only [firstInput, secondInput, reduceCtorEq] at signatures
    | inr b =>
      simp only [firstInput, secondInput, Sum.inr.injEq] at signatures
      exact ih p (graph.parentBefore edge) a b signatures

variable [DecidableEq V] (query : ParallelQuery Value k)

/-- The exact two kinds of raw structural-copy provenance in the appendix's
support calculation. World ordinals distinguish hard-only source copies. -/
def RawAncestorCopy (parent : V → V → Prop) (world : Fin (k+1)) (x : V) : Prop :=
  (world = Fin.last k ∧ ReachWithin parent (fun v => v ≠ query.treatment ∧ query.sourceAt v = none) x query.outcome) ∨
  ∃ (j : V) (source : Fin k), world = source.castSucc ∧ query.sourceAt j = some source ∧
    ReachWithin parent (· ≠ query.treatment) x j ∧
    ReachWithin parent (fun v => v ≠ query.treatment ∧ (query.sourceAt v = none ∨ v = j)) j query.outcome

omit [DecidableEq V] in
private theorem reaches_in_wider_arcs {parent arcs : V → V → Prop}
    (wider : ∀ p x, parent p x → arcs p x) {allowed : V → Prop} {s t : V}
    (reach : ReachWithin parent allowed s t) : ReachWithin arcs allowed s t :=
  ⟨reach.1, reach.2.lift fun ⦃a b⦄ h => ⟨wider a b h.1, h.2⟩⟩

omit [DecidableEq V] in
theorem raw_ancestor_in_wider_arcs {parent arcs : V → V → Prop}
    (wider : ∀ p x, parent p x → arcs p x) {world : Fin (k+1)} {x : V}
    (actual : RawAncestorCopy query parent world x) : RawAncestorCopy query arcs world x := by
  rcases actual with ⟨receiver, route⟩ | ⟨j, source, worldEq, assigned, first, last⟩
  · exact .inl ⟨receiver, reaches_in_wider_arcs wider route⟩
  · exact .inr ⟨j, source, worldEq, assigned, reaches_in_wider_arcs wider first, reaches_in_wider_arcs wider last⟩

theorem raw_ancestor_actual_term {world : Fin (k+1)} {x : V}
    (actual : RawAncestorCopy query graph.parent world x) :
    Subterm (compile graph query.plan (Fin.last k) query.outcome) (compile graph query.plan world x) := by
  rcases actual with ⟨rfl, route⟩ | ⟨j, source, rfl, assigned, first, last⟩
  · exact receiving_occurrence query route
  · exact active_source_occurrence query assigned first last

/-- Selected directed ancestors have raw representatives in the completed
orientation, hence also in its common possible-parent support. -/
theorem directed_ancestor_has_copy {x : V} (reach : ReachWithin graph.parent (· ≠ query.treatment) x query.outcome) :
    ∃ copy : Available query.plan x, RawAncestorCopy query graph.parent copy.val x := by
  classical
  rcases (parallel_support_union (assigned := fun y => query.sourceAt y ≠ none)).mp reach with
    receiving | ⟨j, assigned, sourcePath, receiverPath⟩
  · have free : ReachWithin graph.parent (fun v => v ≠ query.treatment ∧ query.sourceAt v = none) x query.outcome :=
      receiving.weaken (fun _ allow => ⟨allow.1, Classical.byContradiction allow.2⟩)
    exact ⟨⟨Fin.last k, receiver_unassigned query free.1.1 free.1.2⟩, .inl ⟨rfl, free⟩⟩
  · cases sourceAtJ : query.sourceAt j with
    | none => exact (assigned sourceAtJ).elim
    | some source =>
      have trimmed : ReachWithin graph.parent
          (fun v => v ≠ query.treatment ∧ (query.sourceAt v = none ∨ v = j)) j query.outcome :=
        receiverPath.weaken (fun _ allow => ⟨allow.1, allow.2.imp Classical.byContradiction id⟩)
      exact ⟨⟨source.castSucc, source_unassigned query source sourcePath.1⟩,
        .inr ⟨j, source, rfl, sourceAtJ, sourcePath, trimmed⟩⟩

/-- The unique retained common block of a selected name has an actual
ancestral representative. The matched term uses the unchanged original plan. -/
theorem selected_ancestor_realizes_retained_block {x : V}
    {B : V → Type b} {blocks : Blocks query.plan B} {possible : V → V → Prop}
    (stable : StableSignatures blocks possible) (restricts : ∀ p y, graph.parent p y → possible p y)
    (reach : ReachWithin graph.parent (· ≠ query.treatment) x query.outcome)
    (chosen : Available query.plan x)
    (unique : ∀ copy : Available query.plan x, RawAncestorCopy query possible copy.val x →
      blocks x copy = blocks x chosen) :
    Subterm (compile graph query.plan (Fin.last k) query.outcome)
      (compile graph query.plan chosen.val x) := by
  obtain ⟨copy, actual⟩ := directed_ancestor_has_copy query reach
  have same := unique copy (raw_ancestor_in_wider_arcs query restricts actual)
  rw [← same_block_same_compiled_term stable restricts copy chosen same]
  exact raw_ancestor_actual_term query actual

#print axioms same_block_same_compiled_term
#print axioms selected_ancestor_realizes_retained_block

end CtfLean.PAGParallelSharedBlocks
