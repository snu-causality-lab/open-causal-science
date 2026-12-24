import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelRepeatedRows

/-! A treatment bow on an actual ancestral child obstructs recovery
of the child's normalized district from observation. The known-diagram
criterion supplies a positive counterpair for the original event. -/

namespace CtfLean.PAGParallelInvisibleBow

open WorldTerms Congruence NormalizedComponentAtoms CanonicalTermDAG
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource ExecutableUnconditionalDecision
open PAGParallelAncestry PAGParallelNormalization PAGParallelRepeatedRows PAGKnownDiagramWorlds
open RationalFailureCounterpairs FullPrimitiveWorldSemantics

variable {V : Type}

private theorem fixseq_retained {G : IntrinsicSinks.Graph V} {start final : V → Prop} {steps : List V}
    (sequence : FixSeq G start steps final) {x : V} : final x → start x := by
  induction sequence with
  | nil => exact id
  | cons _ _ ih => exact fun remaining => (ih remaining).1

/-- A vertex with a directed and bidirected edge into a still-random
child cannot be fixed before that child. -/
theorem fixing_keeps_bow_parent {G : IntrinsicSinks.Graph V} {start final : V → Prop}
    {x z : V} {steps : List V} (distinct : x ≠ z)
    (arrowToChild : G.directed x z) (spouse : G.bidirected x z)
    (sequence : FixSeq G start steps final) : start x → final z → final x := by
  classical
  induction sequence with
  | nil => exact fun parent _ => parent
  | @cons current fixed rest final fixable later ih =>
    intro parent child
    by_cases removesParent : fixed = x
    · subst fixed
      have randomChild := (fixseq_retained later child).1
      have directed : Walk (arrow G current) x z := .tail (.refl _) ⟨arrowToChild, randomChild⟩
      have bidirected : Walk (biEdge G current) x z :=
        .tail (.refl _) ⟨parent, randomChild, .inl spouse⟩
      exact (distinct (fixable.2 directed bidirected)).elim
    · exact ih ⟨parent, Ne.symm removesParent⟩ child

/-- The observational source cannot supply a district retaining the
child of a bow while excluding that bow's parent. -/
theorem bow_child_district_unavailable [Fintype V]
    {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}
    {x z : V} (arrowToChild : graph.parent x z) (spouse : bidirected x z)
    {block : V → Prop} (childInBlock : block z) (parentOutside : ¬ block x) :
    ¬ IsSuppliedIntrinsic graph bidirected (observationMenu : Unit → List V) block := by
  rintro ⟨experiment, steps, final, sequence, root, _, inDistrict⟩
  have distinct : x ≠ z := fun same => Nat.lt_irrefl _ (same ▸ graph.parentBefore arrowToChild)
  have observed : x ∈ (observationMenu experiment : List V) := by simp [observationMenu]
  have keptChild := (inDistrict z).mp childInBlock
  have keptParent :=
    fixing_keeps_bow_parent (G := ambient graph bidirected) distinct arrowToChild spouse sequence observed keptChild.1
  have edge : biEdge (ambient graph bidirected) final z x := ⟨keptChild.1, keptParent, .inr spouse⟩
  exact parentOutside ((inDistrict x).mpr ⟨keptParent, keptChild.2.tail edge⟩)

variable [DecidableEq V] [Fintype V] {Name : V → Type} [∀ v, Fintype (Name v)]
variable {graph : WorldTerms.Graph V} {bidirected : V → V → Prop} {k : Nat}
variable (query : ParallelQuery Name k)

local notation "Original" => originalAtoms (graph := graph) query
local notation "Normal" => blockAtoms Original (fun _ => True)

/-- The invisible-treatment branch after the compatible single bow.
No assumption on which mediator is last along the active path is needed
for the exact original-world event. -/
theorem treatment_bow_gives_original_counterpair
    (symmetric : ∀ x y, bidirected x y → bidirected y x) (loopless : ∀ x, ¬ bidirected x x)
    {z : V} (direct : graph.parent query.treatment z) (spouse : bidirected query.treatment z)
    (suffix : ReachWithin graph.parent (· ≠ query.treatment) z query.outcome) :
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
  have retained : HasNode Normal z := (normalized_nodes_iff_ancestry query z).mpr suffix
  have noTreatment : ¬ HasNode Normal query.treatment := fun found =>
    (normalized_nodes_iff_ancestry query query.treatment).mp found |>.1 rfl
  let block : V → Prop :=
    fun v => HasNode Normal v ∧ Walk (biEdge (ambient graph bidirected) (HasNode Normal)) z v
  have district : District (ambient graph bidirected) (HasNode Normal) block :=
    ⟨z, retained, fun _ => Iff.rfl⟩
  have unavailable :=
    bow_child_district_unavailable direct spouse (block := block) ⟨retained, .refl _⟩
      (fun found => noTreatment found.1)
  apply of_observational_term_counterpair symmetric loopless query.plan [query.atom]
  apply rejected_structural_query_has_rational_counterpair observationMenu bidirected symmetric Original
  rintro (inconsistent | ⟨_, _, _, available⟩)
  · exact consistent inconsistent
  · exact unavailable (available block district)

#print axioms fixing_keeps_bow_parent
#print axioms bow_child_district_unavailable
#print axioms treatment_bow_gives_original_counterpair

end CtfLean.PAGParallelInvisibleBow
