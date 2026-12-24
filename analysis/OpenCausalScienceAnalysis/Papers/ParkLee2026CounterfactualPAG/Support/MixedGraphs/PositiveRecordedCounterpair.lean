import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RecordedCounterpair
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ParentRecordingContrast
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RenamedFactorProduct

/-! A selected ancestral contrast yields a positive finite counterpair
for the original counterfactual conjunction. -/

namespace CtfLean.PositiveRecordedCounterpair

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization TermDAGEvaluation
open Congruence DomainExtension RecordTermEmbedding ParentRecording RecordedCounterpair
open NormalizedComponentAtoms RenamedNormalization RenamedFactorProduct TermRatioSemantics

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} [∀ x, Fintype (Value x)] {graph : Graph V}
variable {bidirected : V → V → Prop} {retained : V → Prop}

local notation "Values" => RecordDomains.Recorded graph Value
local notation "Shape" => RecordDomains.shape graph Value

@[instance_reducible]
noncomputable def recordedParentFintype (x : V) :
    Fintype (ParentValues Values graph x) := by
  classical
  letI : ∀ p, Fintype (Values p) := RecordDomains.finiteRecorded graph Value
  let equiv : ParentValues Values graph x ≃
      ((p : Subtype (fun v => graph.parent v x)) → Values p.val) :=
    ⟨fun row p => row p.val p.property, fun row p edge => row ⟨p, edge⟩, fun _ => rfl, fun _ => rfl⟩
  exact Fintype.ofEquiv _ equiv.symm

omit [DecidableEq V] [∀ x, Fintype (Value x)] in
private theorem original_eq_included_normal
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

theorem positive_recorded_counterpairs_for_represented_terms {Experiment : Type}
    (nodes : Experiment → List V)
    (dag : TermDAG Value graph retained) (assignment : Assignment Value retained)
    (fallback : Valuation Value) (atoms : List (TermAtom Value graph))
    (represents : Represents dag atoms)
    (agrees : AgreesWithQuery dag assignment) (ancestral : ∀ x present, ReachesQuery dag x present)
    (left right : RealWeights.PositiveModel.{0,0} Value graph bidirected)
    (same : RealWeights.supplied nodes left = RealWeights.supplied nodes right)
    (contrast : mass left.law (dag.assignmentHolds left.mechanism.toModel assignment) ≠
      mass right.law (dag.assignmentHolds right.mechanism.toModel assignment)) :
    let enlarge := extension Shape dag assignment fallback
    ∃ first second : RealWeights.PositiveModel.{0,0} Values graph bidirected,
      Nonempty (Fintype first.State) ∧ Nonempty (Fintype second.State) ∧
      RealWeights.supplied nodes first = RealWeights.supplied nodes second ∧
      termProbability first (atoms.map (includeAtom enlarge)) ≠
        termProbability second (atoms.map (includeAtom enlarge)) := by
  let _ : ∀ x, Fintype (ParentValues Values graph x) := recordedParentFintype (graph := graph) (Value := Value)
  let enlarge := extension Shape dag assignment fallback
  have different :
      mass left.law (fun state => termEventHolds (recordedModel Shape left.mechanism.toModel) state
        (atoms.map (includeAtom enlarge))) ≠
      mass right.law (fun state => termEventHolds (recordedModel Shape right.mechanism.toModel) state
        (atoms.map (includeAtom enlarge))) := by
    rw [recorded_query_mass_eq_assignment Shape dag assignment fallback atoms represents agrees ancestral
      left.mechanism.toModel left.law,
      recorded_query_mass_eq_assignment Shape dag assignment fallback atoms represents agrees ancestral
        right.mechanism.toModel right.law]
    exact contrast
  obtain ⟨first, second, finiteFirst, finiteSecond, agreement, distinguish⟩ :=
    finite_positive_term_counterpair_of_deterministic_contrast Shape nodes
      (fun x => enlarge.embed x (fallback x)) left right (atoms.map (includeAtom enlarge)) same different
  exact ⟨first, second, finiteFirst, finiteSecond, agreement, distinguish⟩

theorem positive_recorded_counterpairs_from_assignment {Experiment : Type}
    (nodes : Experiment → List V)
    (dag : TermDAG Value graph retained) (assignment : Assignment Value retained)
    (fallback : Valuation Value) (atoms : List (TermAtom Value graph)) (consistent : ¬ Inconsistent atoms)
    (represents : Represents dag (blockAtoms atoms (fun _ => True)))
    (agrees : AgreesWithQuery dag assignment) (ancestral : ∀ x present, ReachesQuery dag x present)
    (left right : RealWeights.PositiveModel.{0,0} Value graph bidirected)
    (same : RealWeights.supplied nodes left = RealWeights.supplied nodes right)
    (contrast : mass left.law (dag.assignmentHolds left.mechanism.toModel assignment) ≠
      mass right.law (dag.assignmentHolds right.mechanism.toModel assignment)) :
    let enlarge := extension Shape dag assignment fallback
    ∃ first second : RealWeights.PositiveModel.{0,0} Values graph bidirected,
      Nonempty (Fintype first.State) ∧ Nonempty (Fintype second.State) ∧
      RealWeights.supplied nodes first = RealWeights.supplied nodes second ∧
      termProbability first (atoms.map (includeAtom enlarge)) ≠
        termProbability second (atoms.map (includeAtom enlarge)) := by
  let enlarge := extension Shape dag assignment fallback
  obtain ⟨first, second, finiteFirst, finiteSecond, agreement, distinguish⟩ :=
    positive_recorded_counterpairs_for_represented_terms nodes dag assignment fallback
      (blockAtoms atoms (fun _ => True)) represents agrees ancestral left right same contrast
  refine ⟨first, second, finiteFirst, finiteSecond, agreement, ?_⟩
  change termProbability first (atoms.map (includeAtom enlarge)) ≠
    termProbability second (atoms.map (includeAtom enlarge))
  rw [original_eq_included_normal atoms consistent enlarge first,
    original_eq_included_normal atoms consistent enlarge second]
  exact distinguish

#print axioms positive_recorded_counterpairs_for_represented_terms
#print axioms positive_recorded_counterpairs_from_assignment

end CtfLean.PositiveRecordedCounterpair
