import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RenamedTermDAG
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CanonicalNormalizedDAG
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.IdentifySuppliedExperiments
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RenamedFactorProduct

/-! The successful unconditional test determines the instantiated original
query on every finite choice of the alphabet of each variable. -/

namespace CtfLean.NamedCanonicalUnconditionalSuccess

open WorldTerms Congruence FiniteExogenous TermDAGEvaluation
open CanonicalTermDAG CanonicalNormalizedDAG NormalizedComponentAtoms TermRatioSemantics
open RenamedTermDAG
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource SourceCoordinates
open ComparisonCongruence RenamedNormalization RenamedFactorProduct IdentifyTrace IdentifySuppliedExperiments

variable {V : Type} [Fintype V] {Name Value : V → Type}
variable {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}
variable (atoms : List (TermAtom Name graph)) (names : ∀ x, Name x → Value x)

local notation "Normal" => blockAtoms atoms (fun _ => True)
local notation "Nodes" => HasNode Normal
local notation "DAG" => canonical Normal

/-- Normalization in the symbolic alphabet gives the same event after
instantiating its names in any actual SCM. -/
theorem renamed_original_iff_normalized_atoms {State : Type} (model : Model Value State graph) (state : State)
    (consistent : ¬ Inconsistent atoms) :
    termEventHolds model state (atoms.map (renameAtom names)) ↔
      termEventHolds model state (List.map (renameAtom names) Normal) := by
  refine (renamed_normalized_event_iff names model state _ consistent (chooseForcedValue_correct consistent)).trans ?_
  rw [renamed_block_holds_iff atoms names model state consistent _]
  constructor
  · intro holds x args a _ selected
    exact holds x args a selected
  · intro holds x args a selected
    exact holds x args a trivial selected

omit [Fintype V] in
/-- With distinct names, a symbolic contradiction still makes the
instantiated query probability zero in the actual domain. -/
theorem renamed_unconditional_zero_of_inconsistent (inconsistent : Inconsistent atoms)
    (injective : ∀ x, Function.Injective (names x))
    (model : RealWeights.PositiveModel.{0,0} Value graph bidirected) :
    termProbability model (atoms.map (renameAtom names)) = 0 := by
  apply termProbability_zero_of_impossible
  rintro ⟨tables, accepted⟩
  exact inconsistent_renamed_event_impossible names injective (tableModel Value graph) tables inconsistent accepted

private theorem renamed_probability_eq_normalized (consistent : ¬ Inconsistent atoms)
    (model : RealWeights.PositiveModel.{0,0} Value graph bidirected) :
    termProbability model (atoms.map (renameAtom names)) = termProbability model (List.map (renameAtom names) Normal) := by
  unfold termProbability
  congr 1
  funext state
  exact propext (renamed_original_iff_normalized_atoms atoms names model.mechanism.toModel state consistent)

/-- The same symbolic DAG and consistent available districts identify the
instantiated original conjunction for every alphabet admitting a complete
finite listing of the values of each variable. -/
theorem named_canonical_available_event_identifiable {Experiment : Type}
    (experimentNodes : Experiment → List V) (reference : ReferenceValues Value)
    (consistent : ¬ Inconsistent atoms) (unique : OneNodePerVariable Normal)
    (symbolicConsistency : ∀ block, District (ambient graph bidirected) Nodes block →
      SymbolicallyConsistent DAG block)
    (available : ∀ block, District (ambient graph bidirected) Nodes block →
      IsSuppliedIntrinsic graph bidirected experimentNodes block) :
    CtfLean.Identifiable (RealWeights.supplied experimentNodes) (fun _ => True)
      (fun model : RealWeights.PositiveModel.{0,0} Value graph bidirected =>
        termProbability model (atoms.map (renameAtom names))) := by
  intro first second _ _ same
  have vertices : Enumerated V := ⟨Finset.univ.toList, fun v => Finset.mem_toList.mpr (Finset.mem_univ v)⟩
  have represents := renameDAG_represents names DAG Normal (normalized_canonical_dag atoms consistent unique).1
  have identifies := RealWeights.consistent_available_event_identifiable experimentNodes vertices
    reference (renameDAG names DAG) (List.map (renameAtom names) Normal) represents
    (fun block district => renameDAG_symbolicallyConsistent names DAG block (symbolicConsistency block district))
    available
  exact (renamed_probability_eq_normalized atoms names consistent first).trans
    ((identifies (m₁ := first) (m₂ := second) trivial trivial same).trans
      (renamed_probability_eq_normalized atoms names consistent second).symm)

/-- The successful symbolic Identify branch is sound on every concrete
finite alphabet, with the identical graphical choices and source scopes. -/
theorem named_canonical_identify_success {Experiment : Type}
    (experimentNodes : Experiment → List V) (reference : ReferenceValues Value)
    (consistent : ¬ Inconsistent atoms) (unique : OneNodePerVariable Normal)
    (symbolicConsistency : ∀ block, District (ambient graph bidirected) Nodes block →
      SymbolicallyConsistent DAG block)
    (accepts : ∀ block, District (ambient graph bidirected) Nodes block → ∃ q,
      (∀ v, block v → v ∈ experimentNodes q) ∧ ∃ reductions ≤ Fintype.card V,
        Run (ambient graph bidirected) (fun v => v ∈ experimentNodes q) block true reductions) :
    CtfLean.Identifiable (RealWeights.supplied experimentNodes) (fun _ => True)
      (fun model : RealWeights.PositiveModel.{0,0} Value graph bidirected =>
        termProbability model (atoms.map (renameAtom names))) :=
  named_canonical_available_event_identifiable atoms names experimentNodes reference consistent unique symbolicConsistency
    (fun block district => (supplied_intrinsic_iff_some_identify_success experimentNodes
      (district_induces_district district)).mpr (accepts block district))

#print axioms renamed_original_iff_normalized_atoms
#print axioms renamed_unconditional_zero_of_inconsistent
#print axioms named_canonical_available_event_identifiable
#print axioms named_canonical_identify_success

end CtfLean.NamedCanonicalUnconditionalSuccess
