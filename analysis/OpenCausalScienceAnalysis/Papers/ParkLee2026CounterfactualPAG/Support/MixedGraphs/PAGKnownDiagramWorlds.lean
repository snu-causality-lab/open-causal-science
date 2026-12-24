import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FullPrimitiveWorldSemantics
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RationalFailureCounterpairs
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CompleteUnconditionalDecision

/-! The observational fixed-diagram decision for the original nested
world list in actual independent finite-root full DAG models. -/

namespace CtfLean.PAGKnownDiagramWorlds

open WorldTerms FiniteExogenous TermRatioSemantics
open FullPrimitiveWorldSemantics CliqueRootRecording UniformEvidenceReduction
open RationalWitnessWeights RationalFailureCounterpairs
open ExecutableCongruence ExecutableIdentify ExecutableUnconditionalDecision
open IntrinsicSource IntrinsicKernelPath CompleteUnconditionalDecision

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Name : V → Type} [∀ v, Fintype (Name v)] [∀ v, DecidableEq (Name v)]
variable {graph : Graph V} {bidirected : V → V → Prop} {n : Nat}

def OriginalWorldCounterpair
    (plan : WorldPlan Name n) (atoms : List (WorldAtom Name n)) : Prop :=
  ∃ alphabet : NamedAlphabet Name, NamesPreserved alphabet ∧
    ∃ first second : PositiveModel alphabet.carrier graph bidirected,
    ∃ firstRoots : Presentation first, ∃ secondRoots : Presentation second,
      ExactOrdinaryProjection firstRoots ∧ ExactOrdinaryProjection secondRoots ∧
      RationalRows firstRoots.paddedLaw ∧ RationalRows secondRoots.paddedLaw ∧
      (∀ r a, IsRational (firstRoots.paddedWeight r a)) ∧
      (∀ r a, IsRational (secondRoots.paddedWeight r a)) ∧
      (∀ row, 0 < fullObservation firstRoots row ∧ 0 < fullObservation secondRoots row) ∧
      (∀ row, fullObservation firstRoots row = fullObservation secondRoots row) ∧
      fullNamedWorldMass firstRoots alphabet.interpret plan atoms ≠
        fullNamedWorldMass secondRoots alphabet.interpret plan atoms

def IdentifiableWithFinitePrimitiveRoots
    (plan : WorldPlan Name n) (atoms : List (WorldAtom Name n)) : Prop :=
  ∀ alphabet : NamedAlphabet Name, NamesPreserved alphabet →
    ∀ first second : PositiveModel alphabet.carrier graph bidirected,
    ∀ firstRoots : Presentation first, ∀ secondRoots : Presentation second,
      (∀ row, fullObservation firstRoots row = fullObservation secondRoots row) →
        fullNamedWorldMass firstRoots alphabet.interpret plan atoms =
          fullNamedWorldMass secondRoots alphabet.interpret plan atoms

omit [∀ v, Fintype (Name v)] [∀ v, DecidableEq (Name v)] in
theorem of_observational_term_counterpair
    (symmetric : ∀ x y, bidirected x y → bidirected y x) (loopless : ∀ x, ¬ bidirected x x)
    (plan : WorldPlan Name n) (atoms : List (WorldAtom Name n))
    (pair : HasRationalCounterpair (observationMenu : Unit → List V) bidirected
      (atoms.map (compileAtom graph plan))) :
    OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) plan atoms := by
  obtain ⟨alphabet, preserved, first, second, ⟨firstRoots, firstWeights⟩,
    ⟨secondRoots, secondWeights⟩, _, _, agreement, contrast⟩ := pair
  refine ⟨alphabet, preserved, first, second, firstRoots, secondRoots,
    exactOrdinaryProjection firstRoots symmetric loopless, exactOrdinaryProjection secondRoots symmetric loopless,
    fullPrimitiveRows_rational firstRoots firstWeights, fullPrimitiveRows_rational secondRoots secondWeights,
    fullPrimitiveWeights_rational firstRoots firstWeights, fullPrimitiveWeights_rational secondRoots secondWeights,
    fun row => ⟨fullObservation_positive firstRoots row, fullObservation_positive secondRoots row⟩,
    ?_, ?_⟩
  · intro row
    have supplied := congrFun (congrFun agreement ()) row
    rw [observational_supplied_eq firstRoots, observational_supplied_eq secondRoots] at supplied
    exact supplied
  · rw [fullNamedWorldMass_eq, fullNamedWorldMass_eq]
    exact contrast

omit [∀ v, Fintype (Name v)] [∀ v, DecidableEq (Name v)] in
theorem identifiable_finite_roots_of_term_identifiable
    (plan : WorldPlan Name n) (atoms : List (WorldAtom Name n))
    (identified : UniformFactorIdentifiable (observationMenu : Unit → List V) bidirected
      (atoms.map (compileAtom graph plan))) :
    IdentifiableWithFinitePrimitiveRoots (graph := graph) (bidirected := bidirected) plan atoms := by
  intro alphabet preserved first second firstRoots secondRoots agreement
  have supplied : RealWeights.supplied (observationMenu : Unit → List V) first =
      RealWeights.supplied (observationMenu : Unit → List V) second := by
    funext experiment row
    cases experiment
    rw [observational_supplied_eq firstRoots, observational_supplied_eq secondRoots]
    exact agreement row
  rw [fullNamedWorldMass_eq, fullNamedWorldMass_eq]
  exact identified alphabet (fun v _ _ _ _ equal => preserved v equal)
    (m₁ := first) (m₂ := second) trivial trivial supplied

omit [∀ v, Fintype (Name v)] [∀ v, DecidableEq (Name v)] in
theorem counterpair_refutes_identifiability
    (plan : WorldPlan Name n) (atoms : List (WorldAtom Name n))
    (pair : OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) plan atoms) :
    ¬ IdentifiableWithFinitePrimitiveRoots (graph := graph) (bidirected := bidirected) plan atoms := by
  intro found
  obtain ⟨alphabet, preserved, first, second, firstRoots, secondRoots,
    _, _, _, _, _, _, _, agreement, contrast⟩ := pair
  exact contrast (found alphabet preserved first second firstRoots secondRoots agreement)

section Decision

variable (symmetric : ∀ x y, bidirected x y → bidirected y x) (loopless : ∀ x, ¬ bidirected x x)
variable (parents : Parents graph) (complete : ∀ (x p : V) (edge : graph.parent p x), ⟨p, edge⟩ ∈ parents x)
variable (table : EdgeTable V) (sameGraph : table.graph = ambient graph bidirected)
variable (vertices : List V) (covers : ∀ x, x ∈ vertices)

private theorem singleObservationComplete : ∀ q : Unit, q ∈ ([()] : List Unit) := by
  rintro ⟨⟩
  exact List.mem_cons_self

include symmetric loopless sameGraph covers

theorem rejected_observational_worlds_have_full_primitive_counterpair
    (plan : WorldPlan Name n) (atoms : List (WorldAtom Name n))
    (rejected : decideUnconditional parents complete table vertices [()]
      (observationMenu : Unit → List V) (atoms.map (compileAtom graph plan)) = false) :
    OriginalWorldCounterpair (graph := graph) (bidirected := bidirected) plan atoms :=
  of_observational_term_counterpair symmetric loopless plan atoms
    (rejected_executable_query_has_rational_counterpair observationMenu bidirected symmetric
      parents complete table sameGraph vertices covers [()] singleObservationComplete
      (atoms.map (compileAtom graph plan)) rejected)

/-- The executable fixed-diagram procedure is sound and complete for the
original hard/natural worlds over the finite primitive-root class. -/
theorem observational_world_decision_iff_finite_primitive_identification
    (plan : WorldPlan Name n) (atoms : List (WorldAtom Name n)) :
    decideUnconditional parents complete table vertices [()] (observationMenu : Unit → List V)
        (atoms.map (compileAtom graph plan)) = true ↔
      IdentifiableWithFinitePrimitiveRoots (graph := graph) (bidirected := bidirected) plan atoms := by
  constructor
  · intro accepted
    have measured := (executable_unconditional_correct observationMenu bidirected symmetric parents complete
      table sameGraph vertices covers [()] singleObservationComplete (atoms.map (compileAtom graph plan))).mp accepted
    have finite := (uniform_factor_identifiable_iff_measurable ⟨vertices, covers⟩ observationMenu bidirected
      (atoms.map (compileAtom graph plan))).mpr measured
    exact identifiable_finite_roots_of_term_identifiable plan atoms finite
  · intro identified
    cases decision : decideUnconditional parents complete table vertices [()] observationMenu
        (atoms.map (compileAtom graph plan)) with
    | true => rfl
    | false =>
      exact (counterpair_refutes_identifiability plan atoms
        (rejected_observational_worlds_have_full_primitive_counterpair symmetric loopless parents complete
          table sameGraph vertices covers plan atoms decision) identified).elim

end Decision

#print axioms rejected_observational_worlds_have_full_primitive_counterpair
#print axioms observational_world_decision_iff_finite_primitive_identification

end CtfLean.PAGKnownDiagramWorlds
