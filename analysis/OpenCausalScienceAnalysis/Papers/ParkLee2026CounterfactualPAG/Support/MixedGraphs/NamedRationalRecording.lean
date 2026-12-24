import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NamedRecordedCounterpair
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RationalRecording
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RecordedCounterpair

/-! Preserve the rational primitive weights when recording an original
query interpreted through a name embedding. -/

namespace CtfLean.NamedRecordedCounterpair

open WorldTerms Congruence DomainExtension ComparisonCongruence
open FiniteExogenous TermDAGEvaluation KernelFactorization RecordTermEmbedding ParentRecording
open RenamedTermDAG TermRatioSemantics PositiveRecordedCounterpair RecordedCounterpair
open RationalWitnessWeights CliqueRootRecording
open NormalizedComponentAtoms RenamedNormalization RenamedFactorProduct

variable {V : Type} [Fintype V] [DecidableEq V] {Name Value : V → Type}
variable [∀ x, Fintype (Value x)] {graph : Graph V} {retained : V → Prop}
variable {bidirected : V → V → Prop}

local notation "Values" => RecordDomains.Recorded graph Value
local notation "Shape" => RecordDomains.shape graph Value

/-- A selected assignment contrast on any instantiation (including fresh
values) lifts to a positive finite counterpair for the original named event. -/
theorem named_rational_recorded_counterpairs_from_assignment {Experiment : Type}
    (nodes : Experiment → List V)
    (names : ∀ x, Name x → Value x) (dag : TermDAG Name graph retained)
    (atoms : List (TermAtom Name graph)) (consistent : ¬ Inconsistent atoms)
    (represents : Represents dag (blockAtoms atoms (fun _ => True)))
    (ancestral : ∀ x present, ReachesQuery dag x present)
    (assignment : Assignment Value retained) (fallback : Valuation Value)
    (agrees : AgreesWithQuery (renameDAG names dag) assignment)
    (left right : RealWeights.PositiveModel.{0,0} Value graph bidirected)
    (leftRoots : Presentation left) (rightRoots : Presentation right)
    (leftWeights : ∀ r a, IsRational (leftRoots.weight r a))
    (rightWeights : ∀ r a, IsRational (rightRoots.weight r a))
    (leftRows : RationalRows left.law) (rightRows : RationalRows right.law)
    (same : RealWeights.supplied nodes left = RealWeights.supplied nodes right)
    (contrast : mass left.law ((renameDAG names dag).assignmentHolds left.mechanism.toModel assignment) ≠
      mass right.law ((renameDAG names dag).assignmentHolds right.mechanism.toModel assignment)) :
    let enlarge := extension Shape (renameDAG names dag) assignment fallback
    let renamed := atoms.map (renameAtom (fun x a => enlarge.embed x (names x a)))
    ∃ first second : RealWeights.PositiveModel.{0,0} Values graph bidirected,
      (∃ roots : Presentation first, ∀ r a, IsRational (roots.weight r a)) ∧
      (∃ roots : Presentation second, ∀ r a, IsRational (roots.weight r a)) ∧
      RationalRows first.law ∧ RationalRows second.law ∧
      RealWeights.supplied nodes first = RealWeights.supplied nodes second ∧
      termProbability first renamed ≠ termProbability second renamed := by
  let enlarged := extension Shape (renameDAG names dag) assignment fallback
  let normal := blockAtoms atoms (fun _ => True)
  let newNames : ∀ x, Name x → Values x := fun x a => enlarged.embed x (names x a)
  let _ : ∀ x, Fintype (ParentValues Values graph x) := recordedParentFintype (graph := graph) (Value := Value)
  let normalized := normal.map (renameAtom names)
  let includedAtoms := normalized.map (includeAtom enlarged)
  have representation := renameDAG_represents names dag normal represents
  have reaches (x : V) (present : retained x) : ReachesQuery (renameDAG names dag) x present :=
    rename_preserves_reachability names (ancestral x present)
  have recordContrast :
      mass left.law (fun state => termEventHolds (recordedModel Shape left.mechanism.toModel) state includedAtoms) ≠
      mass right.law (fun state => termEventHolds (recordedModel Shape right.mechanism.toModel) state includedAtoms) := by
    rw [recorded_query_mass_eq_assignment Shape (renameDAG names dag) assignment fallback normalized
        representation agrees reaches left.mechanism.toModel left.law,
      recorded_query_mass_eq_assignment Shape (renameDAG names dag) assignment fallback normalized
        representation agrees reaches right.mechanism.toModel right.law]
    exact contrast
  have tableContrast : mass left.law
      (fun state => tableEvent includedAtoms (responseState (recordedModel Shape left.mechanism.toModel) state)) ≠
      mass right.law
      (fun state => tableEvent includedAtoms (responseState (recordedModel Shape right.mechanism.toModel) state)) := by
    change pushforward (mass left.law) (responseState (recordedModel Shape left.mechanism.toModel))
        (tableEvent includedAtoms) ≠
      pushforward (mass right.law) (responseState (recordedModel Shape right.mechanism.toModel))
        (tableEvent includedAtoms)
    rw [show tableEvent includedAtoms = (fun tables => termEventHolds (tableModel Values graph) tables includedAtoms)
      from rfl, term_event_mass_compression, term_event_mass_compression]
    exact recordContrast
  let reference (x : V) := enlarged.embed x (fallback x)
  obtain ⟨step, firstRows, secondRows, agreement, distinguish⟩ :=
    rational_recorded_response_counterpair Shape nodes reference left right leftRows rightRows
      (tableEvent includedAtoms) same tableContrast
  let rate := searchRate step
  let low := searchRate_pos step
  let high := searchRate_le_one step
  let first := resetPositiveModel Shape reference rate low high left
  let second := resetPositiveModel Shape reference rate low high right
  have rootsFirst := withReset_rational_weights Shape reference rate low high leftRoots leftWeights
  have rootsSecond := withReset_rational_weights Shape reference rate low high rightRoots rightWeights
  have different : termProbability first includedAtoms ≠ termProbability second includedAtoms := by
    rw [termProbability_eq_table_event_mass, termProbability_eq_table_event_mass]
    exact distinguish
  have included := NamedDomainEnlargement.include_renamed_atoms normal enlarged names newNames
    (fun _ _ _ => rfl)
  change termProbability first ((normal.map (renameAtom names)).map (includeAtom enlarged)) ≠
    termProbability second ((normal.map (renameAtom names)).map (includeAtom enlarged)) at different
  rw [included] at different
  have matchesOriginal (model : RealWeights.PositiveModel.{0,0} Values graph bidirected) :
      termProbability model (normal.map (renameAtom newNames)) =
        termProbability model (atoms.map (renameAtom newNames)) := by
    apply congrArg (mass model.law)
    funext state
    apply propext
    have full := renamed_normalized_event_iff newNames model.mechanism.toModel state
      (chooseForcedValue atoms) consistent (chooseForcedValue_correct consistent)
    have onNormal := renamed_block_holds_iff atoms newNames model.mechanism.toModel state
      consistent (fun _ => True)
    exact ⟨fun holds => full.mpr (fun x args a chosen => onNormal.mp holds x args a trivial chosen),
      fun holds => onNormal.mpr (fun x args a _ chosen => full.mp holds x args a chosen)⟩
  rw [matchesOriginal first, matchesOriginal second] at different
  exact ⟨first, second, ⟨leftRoots.withReset Shape reference rate low high, rootsFirst⟩,
    ⟨rightRoots.withReset Shape reference rate low high, rootsSecond⟩, firstRows, secondRows,
    agreement, different⟩

#print axioms named_rational_recorded_counterpairs_from_assignment

end CtfLean.NamedRecordedCounterpair
