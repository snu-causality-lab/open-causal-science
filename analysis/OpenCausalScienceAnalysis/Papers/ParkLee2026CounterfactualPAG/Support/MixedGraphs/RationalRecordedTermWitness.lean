import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PositiveRecordedCounterpair
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RationalRecording

/-! The original counterfactual event contrasts under independent
clique-scoped roots after enriching the endogenous alphabets. -/

namespace CtfLean.PositiveRecordedCounterpair

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization TermDAGEvaluation
open Congruence DomainExtension RecordTermEmbedding ParentRecording RecordedCounterpair
open CliqueRootRecording RationalWitnessWeights PositiveRecordedCounterpair NormalizedComponentAtoms RenamedNormalization RenamedFactorProduct TermRatioSemantics

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} [∀ x, Fintype (Value x)] {graph : Graph V}
variable {bidirected : V → V → Prop} {retained : V → Prop}

local notation "Values" => RecordDomains.Recorded graph Value
local notation "Shape" => RecordDomains.shape graph Value

omit [DecidableEq V] [∀ x, Fintype (Value x)] in
private theorem rational_original_eq_included_normal
    (atoms : List (TermAtom Value graph)) (consistent : ¬ Inconsistent atoms)
    (enlarge : Extension Value Values) (model : RealWeights.PositiveModel.{0,0} Values graph bidirected) :
    termProbability model (atoms.map (includeAtom enlarge)) =
      termProbability model ((blockAtoms atoms (fun _ => True)).map (includeAtom enlarge)) := by
  apply congrArg (mass model.law)
  funext state
  apply propext
  have full := renamed_normalized_event_iff enlarge.embed model.mechanism.toModel state
    (chooseForcedValue atoms) consistent (chooseForcedValue_correct consistent)
  have normalized := renamed_block_holds_iff atoms enlarge.embed model.mechanism.toModel state
    consistent (fun _ => True)
  exact full.trans ⟨fun holds => normalized.mpr (fun x args a _ chosen => holds x args a chosen),
    fun holds x args a chosen => normalized.mp holds x args a trivial chosen⟩

theorem positive_recorded_counterpairs_from_assignment_with_rational_weights {Experiment : Type}
    (nodes : Experiment → List V)
    (dag : TermDAG Value graph retained) (assignment : Assignment Value retained)
    (fallback : Valuation Value) (atoms : List (TermAtom Value graph)) (consistent : ¬ Inconsistent atoms)
    (represents : Represents dag (blockAtoms atoms (fun _ => True)))
    (agrees : AgreesWithQuery dag assignment) (ancestral : ∀ x present, ReachesQuery dag x present)
    (left right : RealWeights.PositiveModel.{0,0} Value graph bidirected)
    (leftRoots : Presentation left) (rightRoots : Presentation right)
    (leftWeights : ∀ r a, IsRational (leftRoots.weight r a))
    (rightWeights : ∀ r a, IsRational (rightRoots.weight r a))
    (leftRows : RationalRows left.law) (rightRows : RationalRows right.law)
    (same : RealWeights.supplied nodes left = RealWeights.supplied nodes right)
    (contrast : mass left.law (dag.assignmentHolds left.mechanism.toModel assignment) ≠
      mass right.law (dag.assignmentHolds right.mechanism.toModel assignment)) :
    let enlarge := extension Shape dag assignment fallback
    ∃ first second : RealWeights.PositiveModel.{0,0} Values graph bidirected,
      (∃ roots : Presentation first, ∀ r a, IsRational (roots.weight r a)) ∧
      (∃ roots : Presentation second, ∀ r a, IsRational (roots.weight r a)) ∧
      RationalRows first.law ∧ RationalRows second.law ∧
      RealWeights.supplied nodes first = RealWeights.supplied nodes second ∧
      termProbability first (atoms.map (includeAtom enlarge)) ≠
        termProbability second (atoms.map (includeAtom enlarge)) := by
  let _ : ∀ x, Fintype (ParentValues Values graph x) := recordedParentFintype (graph := graph) (Value := Value)
  let enlarge := extension Shape dag assignment fallback
  let normal := blockAtoms atoms (fun _ => True)
  have different :
      mass left.law (fun state => termEventHolds (recordedModel Shape left.mechanism.toModel) state
        (normal.map (includeAtom enlarge))) ≠
      mass right.law (fun state => termEventHolds (recordedModel Shape right.mechanism.toModel) state
        (normal.map (includeAtom enlarge))) := by
    rw [recorded_query_mass_eq_assignment Shape dag assignment fallback normal represents agrees ancestral
      left.mechanism.toModel left.law,
      recorded_query_mass_eq_assignment Shape dag assignment fallback normal represents agrees ancestral
        right.mechanism.toModel right.law]
    exact contrast
  let normalizedAtoms := normal.map (includeAtom enlarge)
  have tableContrast : mass left.law
      (fun state => tableEvent normalizedAtoms (responseState (recordedModel Shape left.mechanism.toModel) state)) ≠
      mass right.law
      (fun state => tableEvent normalizedAtoms (responseState (recordedModel Shape right.mechanism.toModel) state)) := by
    change pushforward (mass left.law) (responseState (recordedModel Shape left.mechanism.toModel))
        (tableEvent normalizedAtoms) ≠
      pushforward (mass right.law) (responseState (recordedModel Shape right.mechanism.toModel))
        (tableEvent normalizedAtoms)
    rw [show tableEvent normalizedAtoms = (fun tables => termEventHolds (tableModel Values graph) tables normalizedAtoms)
        from rfl, term_event_mass_compression, term_event_mass_compression]
    exact different
  let reference (x : V) := enlarge.embed x (fallback x)
  obtain ⟨step, firstRows, secondRows, agreement, distinguish⟩ :=
    rational_recorded_response_counterpair Shape nodes reference
      left right leftRows rightRows (tableEvent normalizedAtoms) same tableContrast
  let rate := searchRate step
  let low := searchRate_pos step
  let high := searchRate_le_one step
  let first := resetPositiveModel Shape reference rate low high left
  let second := resetPositiveModel Shape reference rate low high right
  have rootsFirst := withReset_rational_weights Shape reference rate low high leftRoots leftWeights
  have rootsSecond := withReset_rational_weights Shape reference rate low high rightRoots rightWeights
  refine ⟨first, second, ⟨leftRoots.withReset Shape reference rate low high, rootsFirst⟩,
    ⟨rightRoots.withReset Shape reference rate low high, rootsSecond⟩, firstRows, secondRows, agreement, ?_⟩
  change termProbability first (atoms.map (includeAtom enlarge)) ≠
    termProbability second (atoms.map (includeAtom enlarge))
  rw [rational_original_eq_included_normal atoms consistent enlarge first,
    rational_original_eq_included_normal atoms consistent enlarge second,
    termProbability_eq_table_event_mass, termProbability_eq_table_event_mass]
  exact distinguish

#print axioms positive_recorded_counterpairs_from_assignment_with_rational_weights

end CtfLean.PositiveRecordedCounterpair
