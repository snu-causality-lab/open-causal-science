import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RationalCanonicalInconsistent
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RationalNamedUnavailable
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RationalRepeatedVariable
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ExecutableUnconditionalDecision

/-! Every rejected unconditional query has a finite rational-weight
counterpair, in the same name-preserving SCM class. -/

namespace CtfLean.RationalFailureCounterpairs

open WorldTerms FiniteExogenous Congruence ComparisonCongruence TermDAGEvaluation
open CanonicalTermDAG NormalizedComponentAtoms UniformEvidenceReduction
open CliqueRootRecording RationalWitnessWeights TermRatioSemantics
open RepeatedVariableFailure CanonicalInconsistentDistrict NamedUnavailableFailure
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource DistrictFiniteBlocks
open ExecutableCongruence ExecutableIdentify ExecutableUnconditionalDecision

variable {V : Type} [Fintype V] [DecidableEq V] {Name : V → Type}
variable [∀ v, Fintype (Name v)] {graph : WorldTerms.Graph V} {Experiment : Type}

def HasRationalCounterpair (experiments : Experiment → List V) (bidirected : V → V → Prop)
    (atoms : List (TermAtom Name graph)) : Prop :=
  ∃ alphabet : NamedAlphabet Name, NamesPreserved alphabet ∧
    ∃ first second : PositiveModel alphabet.carrier graph bidirected,
      (∃ roots : Presentation first, ∀ r a, IsRational (roots.weight r a)) ∧
      (∃ roots : Presentation second, ∀ r a, IsRational (roots.weight r a)) ∧
      RationalRows first.law ∧ RationalRows second.law ∧
      RealWeights.supplied experiments first = RealWeights.supplied experiments second ∧
      termProbability first (atoms.map (renameAtom alphabet.interpret)) ≠
        termProbability second (atoms.map (renameAtom alphabet.interpret))

local notation "normal(" atoms ")" => blockAtoms atoms (fun _ => True)

theorem rejected_structural_query_has_rational_counterpair
    (experiments : Experiment → List V) (bidirected : V → V → Prop)
    (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (atoms : List (TermAtom Name graph)) (rejected : ¬ StructuralSuccess atoms bidirected experiments) :
    HasRationalCounterpair experiments bidirected atoms := by
  classical
  have consistent : ¬ Inconsistent atoms := fun impossible => rejected (Or.inl impossible)
  by_cases unique : OneNodePerVariable normal(atoms)
  · by_cases guards : ∀ block, District (ambient graph bidirected) (HasNode normal(atoms)) block →
        SymbolicallyConsistent (canonical normal(atoms)) block
    · have missing : ∃ block, District (ambient graph bidirected) (HasNode normal(atoms)) block ∧
          ¬ IsSuppliedIntrinsic graph bidirected experiments block := by
        by_contra no
        apply rejected
        right
        refine ⟨consistent, unique, guards, ?_⟩
        intro block district
        exact Classical.byContradiction fun fails => no ⟨block, district, fails⟩
      obtain ⟨_, district, notAvailable⟩ := missing
      exact unavailable_named_rational_counterpair atoms experiments consistent unique symmetric guards
        district notAvailable
    · have failed : ∃ block, District (ambient graph bidirected) (HasNode normal(atoms)) block ∧
          ¬ SymbolicallyConsistent (canonical normal(atoms)) block := by
        by_contra no
        apply guards
        intro block district
        exact Classical.byContradiction fun bad => no ⟨block, district, bad⟩
      obtain ⟨target, district, notConsistent⟩ := failed
      obtain ⟨component, members, inside⟩ := district_as_connected_finset symmetric district
      have same : target = fun v => v ∈ component.val :=
        funext fun v => propext (members v)
      exact inconsistent_district_named_rational_counterpair experiments atoms consistent unique symmetric
        component inside (by simpa only [← same] using notConsistent)
  · exact repeated_variable_counterpair_with_rational_private_roots experiments bidirected atoms consistent unique

/-- A false result from the existing Boolean unconditional decision
guarantees two positive finite models with exact rational weights. -/
theorem rejected_executable_query_has_rational_counterpair [∀ v, DecidableEq (Name v)]
    (experiments : Experiment → List V) (bidirected : V → V → Prop)
    (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (parents : Parents graph) (complete : ∀ (x p : V) (edge : graph.parent p x), ⟨p, edge⟩ ∈ parents x)
    (table : EdgeTable V) (sameGraph : table.graph = ambient graph bidirected)
    (vertices : List V) (covers : ∀ x, x ∈ vertices)
    (experimentIDs : List Experiment) (completeExperiments : ∀ q, q ∈ experimentIDs)
    (atoms : List (TermAtom Name graph))
    (rejected : decideUnconditional parents complete table vertices experimentIDs experiments atoms = false) :
    HasRationalCounterpair experiments bidirected atoms := by
  apply rejected_structural_query_has_rational_counterpair experiments bidirected symmetric atoms
  intro successful
  have accepted := (decideUnconditional_spec parents complete atoms table sameGraph vertices covers
    experimentIDs completeExperiments experiments).mpr successful
  rw [rejected] at accepted
  contradiction

#print axioms rejected_structural_query_has_rational_counterpair
#print axioms rejected_executable_query_has_rational_counterpair

end CtfLean.RationalFailureCounterpairs
