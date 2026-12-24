import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelRepeatedRows
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelActiveRoutes

/-! Different hard treatment values in one actual normalized district
give a whole-event counterpair. The selected mediator and its receiving
child realize this conflict after the single internal bow. -/

namespace CtfLean.PAGParallelContextCounterpair

open WorldTerms Congruence NormalizedComponentAtoms CanonicalTermDAG TermDAGEvaluation
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource ExecutableUnconditionalDecision
open PAGParallelAncestry PAGParallelOccurrences PAGParallelNormalization PAGParallelRepeatedRows
open PAGParallelOrientedRows PAGParallelActiveRoutes PAGKnownDiagramWorlds
open RationalFailureCounterpairs FullPrimitiveWorldSemantics

variable {V : Type} {Name : V → Type} {graph : WorldTerms.Graph V}
variable {bidirected : V → V → Prop} {k : Nat}

private theorem canonical_named_parent_setting (atoms : List (TermAtom Name graph))
    (unique : OneNodePerVariable atoms) {x p : V} (edge : graph.parent p x)
    {args : (parent : V) → graph.parent parent x → Term Name graph parent}
    (present : Appears atoms (.mechanism x args)) {a : Name p}
    (literal : args p edge = .constant p a) :
    (canonical atoms).argSetting x ⟨args, present⟩ p edge = .named a := by
  let node : HasNode atoms x := ⟨args, present⟩
  let children (parent : V) (e : graph.parent parent x) : Term Name graph parent :=
    match (canonical atoms).args x node parent e with
    | .named value => .constant parent value
    | .node child => (canonical atoms).term parent child
  have unfolded : (canonical atoms).term x node = .mechanism x children := by
    rw [TermDAG.term]
    apply congrArg (Term.mechanism x)
    funext q pq
    unfold children
    cases (canonical atoms).args x node q pq <;> rfl
  have canonicalAppears := canonical_retained_term_appears atoms unique x node
  rw [unfolded] at canonicalAppears
  have argsEq := unique x children args canonicalAppears present
  have childEq : children p edge = .constant p a :=
    (congrFun (congrFun argsEq p) edge).trans literal
  change (canonical atoms).argSetting x node p edge = .named a
  unfold TermDAG.argSetting
  unfold children at childEq
  cases found : (canonical atoms).args x node p edge with
  | named name =>
    rw [found] at childEq
    have same : name = a := by injection childEq
    exact congrArg TermDAGEvaluation.Argument.named same
  | node input =>
    rw [found] at childEq
    change (canonical atoms).term p input = .constant p a at childEq
    rw [TermDAG.term] at childEq
    cases childEq

variable [DecidableEq V] [Fintype V] [∀ v, Fintype (Name v)]
variable (query : ParallelQuery Name k)

local notation "Original" => originalAtoms (graph := graph) query
local notation "Normal" => blockAtoms Original (fun _ => True)

set_option maxHeartbeats 1000000 in
theorem two_distinct_labels_in_actual_district_give_original_counterpair
    (symmetric : ∀ x y, bidirected x y → bidirected y x) (loopless : ∀ x, ¬ bidirected x x)
    {j z : V} (toJ : graph.parent query.treatment j) (toZ : graph.parent query.treatment z)
    {a b : Name query.treatment} (different : a ≠ b)
    (leftRow : HasTreatmentRow query toJ a) (rightRow : HasTreatmentRow query toZ b)
    (connected : Walk (biEdge (ambient graph bidirected) (HasNode Normal)) j z) :
    OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) query.plan [query.atom] := by
  have head : compileAtom graph query.plan query.atom =
      targetAtom (.mechanism query.outcome (fun p _ => compile graph query.plan (Fin.last k) p))
        query.outcomeValue := by
    unfold compileAtom ParallelQuery.atom
    simp only
    rw [compile, query.receiver_outcome_unassigned]
  have consistent : ¬ Inconsistent Original := by
    simp only [originalAtoms, head]
    exact singleton_mechanism_consistent _ query.outcomeValue
  have retained : compileAtom graph query.plan query.atom ∈ Normal := by
    simp only [originalAtoms, head]
    exact (normalized_atom_iff _ query.outcomeValue _).mpr rfl
  obtain ⟨leftArgs, appearsLeft, labelLeft⟩ := leftRow
  obtain ⟨rightArgs, appearsRight, labelRight⟩ := rightRow
  have leftPresent : Appears Normal (.mechanism j leftArgs) := ⟨_, retained, .inl appearsLeft⟩
  have rightPresent : Appears Normal (.mechanism z rightArgs) := ⟨_, retained, .inl appearsRight⟩
  let block : V → Prop := fun v => HasNode Normal v ∧ Walk (biEdge (ambient graph bidirected) (HasNode Normal)) j v
  have district : District (ambient graph bidirected) (HasNode Normal) block :=
    ⟨j, ⟨leftArgs, leftPresent⟩, fun _ => Iff.rfl⟩
  have inLeft : block j := ⟨⟨leftArgs, leftPresent⟩, .refl _⟩
  have inRight : block z := ⟨⟨rightArgs, rightPresent⟩, connected⟩
  apply of_observational_term_counterpair symmetric loopless query.plan [query.atom]
  apply rejected_structural_query_has_rational_counterpair observationMenu bidirected symmetric Original
  rintro (inconsistent | ⟨_, unique, guards, _⟩)
  · exact consistent inconsistent
  · have leftLabel := canonical_named_parent_setting Normal unique toJ leftPresent labelLeft
    have rightLabel := canonical_named_parent_setting Normal unique toZ rightPresent labelRight
    have same := guards block district query.treatment (.named a) (.named b)
      (.inr ⟨j, ⟨leftArgs, leftPresent⟩, inLeft, toJ, leftLabel.symm⟩)
      (.inr ⟨z, ⟨rightArgs, rightPresent⟩, inRight, toZ, rightLabel.symm⟩)
    exact different (by injection same)

/-- After adding the one bow, the source mediator row and its receiving
child row have different (X) settings in one actual c-component. The
counterpair is for the original parallel event and the full observation. -/
theorem internal_bow_context_gives_original_counterpair
    (symmetric : ∀ x y, bidirected x y → bidirected y x) (loopless : ∀ x, ¬ bidirected x x)
    {j z : V} {source : Fin k} (assigned : query.sourceAt j = some source)
    (different : query.hardReceiving ≠ query.hardSource source)
    (toJ : graph.parent query.treatment j) (toZ : graph.parent query.treatment z)
    (direct : graph.parent j z) (spouse : bidirected j z)
    (suffix : ReachWithin graph.parent (ReceivingVertices query) z query.outcome) :
    OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) query.plan [query.atom] := by
  have notTreatment : j ≠ query.treatment := fun equal =>
    Nat.lt_irrefl _ (equal ▸ graph.parentBefore toJ)
  have fromChild : ReachWithin graph.parent (ActiveVertices query j) z query.outcome :=
    suffix.weaken (fun _ present => ⟨present.1, .inl present.2⟩)
  have active : ReachWithin graph.parent (ActiveVertices query j) j query.outcome :=
    ((ReachWithin.refl ⟨notTreatment, .inr rfl⟩).tail direct fromChild.1).trans fromChild
  have leftRow := source_treatment_row query toJ assigned (ReachWithin.refl notTreatment) active
  have rightRow := receiving_treatment_row query toZ suffix
  have retainedJ := (normalized_nodes_iff_ancestry query j).mpr (active.weaken (fun _ present => present.1))
  have retainedZ := (normalized_nodes_iff_ancestry query z).mpr (suffix.weaken (fun _ present => present.1))
  have connected : Walk (biEdge (ambient graph bidirected) (HasNode Normal)) j z :=
    .tail (.refl _) ⟨retainedJ, retainedZ, .inl spouse⟩
  exact two_distinct_labels_in_actual_district_give_original_counterpair query symmetric loopless
    toJ toZ (Ne.symm different) leftRow rightRow connected

#print axioms two_distinct_labels_in_actual_district_give_original_counterpair
#print axioms internal_bow_context_gives_original_counterpair

end CtfLean.PAGParallelContextCounterpair
