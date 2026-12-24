import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NamedRecordedCounterpair
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteFactorCounterpairs
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CanonicalUnavailableDistrict
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FreshGuardAssignment
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NamedLocalCriterion

/-! An unavailable district yields a finite counterpair for the original
symbolic query, regardless of how many names it uses at each variable. -/

namespace CtfLean.NamedUnavailableFailure

open WorldTerms Congruence FiniteExogenous KernelFactorization TermDAGEvaluation
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource SourceCoordinates
open CanonicalTermDAG CanonicalNormalizedDAG NormalizedComponentAtoms
open FreshGuardAssignment RenamedTermDAG NamedRecordedCounterpair
open NamedLocalCriterion UniformEvidenceReduction UnavailableAssignmentContrast
open FiniteFactorCounterpairs

variable {V : Type} [Fintype V] [DecidableEq V] {Name : V → Type}
variable [∀ x, Fintype (Name x)] {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}

local notation "Base" => FreshGuardAssignment.Alphabet Name

private noncomputable def freshAlphabet : NamedAlphabet Name :=
  ⟨Base, fun _ => inferInstance, error, includeName⟩

omit [Fintype V] [DecidableEq V] in
private theorem atLeastTwo (v : V) : 1 < Fintype.card ((freshAlphabet (Name := Name)).carrier v) := by
  change 1 < Fintype.card (Name v ⊕ Bool)
  rw [Fintype.card_sum, Fintype.card_bool]
  omega

variable (atoms : List (TermAtom Name graph))

local notation "Normal" => blockAtoms atoms (fun _ => True)
local notation "Nodes" => HasNode Normal
local notation "DAG" => canonical Normal

/-- For every named query, start on an alphabet with room for a fresh
value and a reference value at each variable before recording its parents. -/
theorem unavailable_finite_counterpair {Experiment : Type}
    (experiments : Experiment → List V)
    (consistent : ¬ Inconsistent atoms) (unique : OneNodePerVariable Normal)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (symbolic : ∀ block, District (ambient graph bidirected) Nodes block →
      SymbolicallyConsistent DAG block)
    {target : V → Prop} (district : District (ambient graph bidirected) Nodes target)
    (unavailable : ¬ IsSuppliedIntrinsic graph bidirected experiments target) :
    Nonempty (FiniteCounterpair experiments bidirected atoms) := by
  classical
  let base := freshAlphabet (Name := Name)
  let dag := renameDAG base.interpret DAG
  let _ := responseTableFintype (graph := graph) base
  let reference := referenceValues base
  let assignment := select DAG
  have atLeast : ∀ v, 1 < Fintype.card (base.carrier v) := atLeastTwo
  have offReference (v : V) (present : Nodes v) : assignment v present ≠ reference.reference v :=
    error_absent_from_selected_output DAG v present
  have agrees : AgreesWithQuery dag assignment := selected_extends_query DAG
  have consistentRenamed (block : V → Prop) (member : District (ambient graph bidirected) Nodes block) :
      SymbolicallyConsistent dag block :=
    renameDAG_symbolicallyConsistent base.interpret DAG block (symbolic block member)
  obtain ⟨left, right, same, contrast⟩ :=
    unavailable_consistent_district_assignment_counterpair experiments (finite_enumerated V) reference
      (distinct_alternative base atLeast) symmetric atLeast dag assignment agrees offReference
      base.reference consistentRenamed district unavailable
  obtain ⟨represents, ancestral⟩ := normalized_canonical_dag atoms consistent unique
  let enlarge := RecordTermEmbedding.extension (RecordDomains.shape graph Base) dag assignment base.reference
  obtain ⟨first, second, firstFinite, secondFinite, agreement, different⟩ :=
    named_recorded_counterpairs_from_assignment experiments base.interpret DAG atoms consistent
      represents ancestral assignment base.reference agrees left right same contrast
  let alphabet : NamedAlphabet Name :=
    ⟨RecordDomains.Recorded graph Base, RecordDomains.finiteRecorded graph Base,
      fun v => enlarge.embed v (base.reference v), fun v a => enlarge.embed v (base.interpret v a)⟩
  have preserved : NamedDomainEnlargement.FactorNamesAreDistinct atoms alphabet.interpret := by
    intro v a b _ _ equal
    apply includeName_injective v
    exact (enlarge.project_embed v (base.interpret v a)).symm.trans
      ((congrArg (enlarge.project v) equal).trans (enlarge.project_embed v (base.interpret v b)))
  exact ⟨⟨alphabet, preserved, first, second, firstFinite, secondFinite, agreement, different⟩⟩

#print axioms unavailable_finite_counterpair

end CtfLean.NamedUnavailableFailure
