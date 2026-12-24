import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InconsistentAssignmentWitness
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NamedRationalRecording
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CanonicalNormalizedDAG
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FreshGuardAssignment
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.DistrictFiniteBlocks
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NamedLocalCriterion
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteFactorCounterpairs

/-! The inconsistent-district branch applied to the original normalized
query, with a name-preserving finite counterpair. -/

namespace CtfLean.CanonicalInconsistentDistrict

open WorldTerms Congruence FiniteExogenous TermDAGEvaluation NormalizedComponentAtoms
open CanonicalTermDAG CanonicalNormalizedDAG RenamedTermDAG
open FreshGuardAssignment InconsistentAssignmentWitness DistrictFiniteBlocks
open CompleteMomentLabels NamedRecordedCounterpair UniformEvidenceReduction
open NamedLocalCriterion ComparisonCongruence RecordTermEmbedding TermRatioSemantics
open FiniteFactorCounterpairs SourceCoordinates
open RationalWitnessWeights CliqueRootRecording

variable {V : Type} [Fintype V] [DecidableEq V] {Name : V → Type}
variable [∀ v, Fintype (Name v)] {graph : Graph V} {bidirected : V → V → Prop}
variable {Experiment : Type}

local notation "normal(" atoms ")" => blockAtoms atoms (fun _ => True)

set_option maxHeartbeats 1500000 in
theorem inconsistent_district_named_rational_counterpair
    (experimentNodes : Experiment → List V) (atoms : List (TermAtom Name graph))
    (consistent : ¬ Inconsistent atoms) (unique : OneNodePerVariable normal(atoms))
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (component : Block (Connected bidirected))
    (inside : ∀ v ∈ component.val, HasNode normal(atoms) v)
    (inconsistent : ¬ SymbolicallyConsistent (canonical normal(atoms)) (· ∈ component.val)) :
    ∃ alphabet : NamedAlphabet Name, NamesPreserved alphabet ∧
      ∃ first second : RealWeights.PositiveModel.{0,0} alphabet.carrier graph bidirected,
        (∃ roots : Presentation first, ∀ r a, IsRational (roots.weight r a)) ∧
        (∃ roots : Presentation second, ∀ r a, IsRational (roots.weight r a)) ∧
        RationalRows first.law ∧ RationalRows second.law ∧
        RealWeights.supplied experimentNodes first = RealWeights.supplied experimentNodes second ∧
        termProbability first (atoms.map (renameAtom alphabet.interpret)) ≠
          termProbability second (atoms.map (renameAtom alphabet.interpret)) := by
  classical
  let dag := canonical normal(atoms)
  let _ (v : V) : Fintype (Alphabet Name v) := inferInstance
  let _ (v : V) : Fintype (ResponseTable (Alphabet Name) graph v) := Fintype.ofFinite _
  let alphabet : NamedAlphabet Name := ⟨Alphabet Name, fun _ => inferInstance, error, includeName⟩
  let reference := referenceValues alphabet
  have different (v : V) (a : Alphabet Name v) : ∃ b, b ≠ a := by
    by_cases e : (.inr true : Alphabet Name v) = a
    · exact ⟨.inr false, by rw [← e]; simp⟩
    · exact ⟨.inr true, e⟩
  have room (v : V) : 1 < Fintype.card (Alphabet Name v) := by
    change 1 < Fintype.card (Name v ⊕ Bool)
    rw [Fintype.card_sum, Fintype.card_bool]
    omega
  have proofOfInconsistency :
      ¬ SymbolicallyConsistent (renameDAG includeName dag) (· ∈ component.val) :=
    fun after => inconsistent ((renameDAG_symbolicallyConsistent_iff includeName
      (fun v => includeName_injective v) dag (· ∈ component.val)).mp after)
  obtain ⟨left, right, ⟨leftRoots, leftWeights⟩, ⟨rightRoots, rightWeights⟩, leftRows, rightRows, same, contrast⟩ :=
    rational_inconsistent_assignment_counterpair
    experimentNodes (finite_enumerated V) reference different symmetric room
    (renameDAG includeName dag) (select dag) (selected_extends_query dag) component inside
    (inconsistent_block_card dag component inconsistent)
    (selected_distinguishes_requested_symbols dag (· ∈ component.val)) error
    (fun v present _ => (error_absent_from_selected_output dag v present).symm)
    (fun v present _ => error_absent_from_selected_parent_row dag v present) proofOfInconsistency
  obtain ⟨represents, reach⟩ := normalized_canonical_dag atoms consistent unique
  obtain ⟨first, second, firstRoots, secondRoots, firstRows, secondRows, equalInputs, differentQuery⟩ :=
    named_rational_recorded_counterpairs_from_assignment experimentNodes includeName dag atoms consistent
      represents reach (select dag) error (selected_extends_query dag) left right leftRoots rightRoots
      leftWeights rightWeights leftRows rightRows same contrast.ne
  let enlarge := extension (RecordDomains.shape graph (Alphabet Name)) (renameDAG includeName dag) (select dag) error
  let larger : NamedAlphabet Name :=
    ⟨RecordDomains.Recorded graph (Alphabet Name), RecordDomains.finiteRecorded graph (Alphabet Name),
      fun v => enlarge.embed v (error v), fun v a => enlarge.embed v (includeName v a)⟩
  have names : NamesPreserved larger := by
    intro v a b h
    have same := congrArg (enlarge.project v) h
    change enlarge.project v (enlarge.embed v (includeName v a)) =
      enlarge.project v (enlarge.embed v (includeName v b)) at same
    exact includeName_injective v (by simpa only [enlarge.project_embed] using same)
  exact ⟨larger, names, first, second, firstRoots, secondRoots, firstRows, secondRows, equalInputs, differentQuery⟩

#print axioms inconsistent_district_named_rational_counterpair

end CtfLean.CanonicalInconsistentDistrict
