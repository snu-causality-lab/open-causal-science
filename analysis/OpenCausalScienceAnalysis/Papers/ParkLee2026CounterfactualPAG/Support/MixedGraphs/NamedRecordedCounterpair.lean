import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PositiveRecordedCounterpair
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RenamedTermDAG
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NamedDomainEnlargement

/-! Parent recording after instantiating a symbolic query on a fresh alphabet. -/

namespace CtfLean.NamedRecordedCounterpair

open WorldTerms Congruence DomainExtension ComparisonCongruence
open FiniteExogenous TermDAGEvaluation KernelFactorization RecordTermEmbedding ParentRecording
open RenamedTermDAG TermRatioSemantics PositiveRecordedCounterpair
open NormalizedComponentAtoms RenamedNormalization RenamedFactorProduct

variable {V : Type} [Fintype V] [DecidableEq V] {Name Value : V → Type}
variable [∀ x, Fintype (Value x)] {graph : Graph V} {retained : V → Prop}
variable {bidirected : V → V → Prop}

local notation "Values" => RecordDomains.Recorded graph Value
local notation "Shape" => RecordDomains.shape graph Value

omit [Fintype V] [DecidableEq V] [∀ x, Fintype (Value x)] in
theorem rename_preserves_reachability (names : ∀ x, Name x → Value x)
    {dag : TermDAG Name graph retained} {x : V} {present : retained x}
    (prior : ReachesQuery dag x present) :
    ReachesQuery (renameDAG names dag) x present := by
  induction prior with
  | @query x present a queried =>
    exact .query present (value := names x a) (by simp [renameDAG, queried])
  | @argument child parent childPresent parentPresent edge chosen _ ih =>
    refine .argument edge ?_ ih
    simp [renameDAG, renameArgument, chosen]

/-- A selected assignment contrast on any instantiation (including fresh
values) lifts to a positive finite counterpair for the original named event. -/
theorem named_recorded_counterpairs_from_assignment {Experiment : Type}
    (nodes : Experiment → List V)
    (names : ∀ x, Name x → Value x) (dag : TermDAG Name graph retained)
    (atoms : List (TermAtom Name graph)) (consistent : ¬ Inconsistent atoms)
    (represents : Represents dag (blockAtoms atoms (fun _ => True)))
    (ancestral : ∀ x present, ReachesQuery dag x present)
    (assignment : Assignment Value retained) (fallback : Valuation Value)
    (agrees : AgreesWithQuery (renameDAG names dag) assignment)
    (left right : RealWeights.PositiveModel.{0,0} Value graph bidirected)
    (same : RealWeights.supplied nodes left = RealWeights.supplied nodes right)
    (contrast : mass left.law ((renameDAG names dag).assignmentHolds left.mechanism.toModel assignment) ≠
      mass right.law ((renameDAG names dag).assignmentHolds right.mechanism.toModel assignment)) :
    let enlarge := extension Shape (renameDAG names dag) assignment fallback
    let renamed := atoms.map (renameAtom (fun x a => enlarge.embed x (names x a)))
    ∃ first second : RealWeights.PositiveModel.{0,0} Values graph bidirected,
      Nonempty (Fintype first.State) ∧ Nonempty (Fintype second.State) ∧
      RealWeights.supplied nodes first = RealWeights.supplied nodes second ∧
      termProbability first renamed ≠ termProbability second renamed := by
  let enlarged := extension Shape (renameDAG names dag) assignment fallback
  let normal := blockAtoms atoms (fun _ => True)
  let newNames : ∀ x, Name x → Values x := fun x a => enlarged.embed x (names x a)
  obtain ⟨first, second, finiteFirst, finiteSecond, agreement, different⟩ :=
    positive_recorded_counterpairs_for_represented_terms nodes (renameDAG names dag) assignment fallback
      (normal.map (renameAtom names)) (renameDAG_represents names dag normal represents) agrees
      (fun x present => rename_preserves_reachability names (ancestral x present)) left right same contrast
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
  exact ⟨first, second, finiteFirst, finiteSecond, agreement, different⟩

#print axioms named_recorded_counterpairs_from_assignment

end CtfLean.NamedRecordedCounterpair
