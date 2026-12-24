import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NamedUnavailableFailure
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CliqueRootRepeatedVariable
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.MeasurableQueryExpression
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ConditionalOracleDegenerate

/-! The original-query decision obtained from normalization, the three
failure constructions, and the verified supplied-kernel expression. -/

namespace CtfLean.UnconditionalDecision

open WorldTerms Congruence FiniteExogenous TermDAGEvaluation
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource
open CanonicalTermDAG NormalizedComponentAtoms IdentifyTrace IdentifySuppliedExperiments
open UniformConditionalTheorem UniformEvidenceReduction
open FiniteFactorCounterpairs NamedUnavailableFailure MeasurableQueryExpression
open RepeatedVariableFailure CliqueRootRecording

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Name : V → Type} [∀ x, Fintype (Name x)]
variable {graph : WorldTerms.Graph V} {Experiment : Type}

local notation "Atoms" => List (TermAtom Name graph)
local notation "Normal(" atoms ")" => blockAtoms atoms (fun _ => True)
local notation "Nodes(" atoms ")" => HasNode (Normal(atoms))
local notation "DAG(" atoms ")" => canonical (Normal(atoms))

def AllGuardsConsistent (bidirected : V → V → Prop) (atoms : Atoms) : Prop :=
  ∀ block, District (ambient graph bidirected) (Nodes(atoms)) block →
    SymbolicallyConsistent (DAG(atoms)) block

def AllDistrictsAvailable (experiments : Experiment → List V)
    (bidirected : V → V → Prop) (atoms : Atoms) : Prop :=
  ∀ block, District (ambient graph bidirected) (Nodes(atoms)) block →
    IsSuppliedIntrinsic graph bidirected experiments block

def Accepts (experiments : Experiment → List V) (bidirected : V → V → Prop) (atoms : Atoms) : Prop :=
  Inconsistent atoms ∨
    (OneNodePerVariable (Normal(atoms)) ∧ AllGuardsConsistent bidirected atoms ∧
      AllDistrictsAvailable experiments bidirected atoms)

/-- This interface isolates the remaining countermodel construction in
the unconditional proof. The other two failures are derived below. -/
def InconsistentDistrictCounterpairs (experiments : Experiment → List V)
    (bidirected : V → V → Prop) : Prop :=
  ∀ (atoms : Atoms), ¬ Inconsistent atoms → OneNodePerVariable (Normal(atoms)) →
    ∀ block, District (ambient graph bidirected) (Nodes(atoms)) block →
      ¬ SymbolicallyConsistent (DAG(atoms)) block →
      Nonempty (FiniteCounterpair experiments bidirected atoms)

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (Name v)] in
private theorem finiteState {Value : V → Type} {bidirected : V → V → Prop}
    {model : RealWeights.PositiveModel.{0,0} Value graph bidirected}
    (roots : Nonempty (Presentation model)) : Nonempty (Fintype model.State) := by
  obtain ⟨presentation⟩ := roots
  let _ := presentation.rootFinite
  let _ := presentation.rootDecidableEq
  let _ := presentation.rootValueFinite
  exact ⟨Fintype.ofEquiv _ presentation.encode⟩

private theorem repeatedCounterpair (experiments : Experiment → List V)
    (bidirected : V → V → Prop) (atoms : Atoms) (consistent : ¬ Inconsistent atoms)
    (repeated : ¬ OneNodePerVariable (Normal(atoms))) :
    Nonempty (FiniteCounterpair experiments bidirected atoms) := by
  obtain ⟨alphabet, preserved, first, second, firstRoots, secondRoots, agreement, contrast⟩ :=
    repeated_variable_counterpair_with_private_roots experiments bidirected atoms consistent repeated
  exact ⟨⟨alphabet, fun v _ _ _ _ eq => preserved v eq, first, second,
    finiteState firstRoots, finiteState secondRoots, agreement, contrast⟩⟩

structure CheckedReply (experiments : Experiment → List V)
    (bidirected : V → V → Prop) (atoms : Atoms) where
  reply : FactorOracleResult experiments bidirected atoms
  branch : reply.accepted = true ↔ Accepts experiments bidirected atoms
  finiteFailure : reply.accepted = false → Nonempty (FiniteCounterpair experiments bidirected atoms)

private noncomputable def failingReply (experiments : Experiment → List V)
    (bidirected : V → V → Prop) (atoms : Atoms)
    (rejected : ¬ Accepts experiments bidirected atoms)
    (witness : Nonempty (FiniteCounterpair experiments bidirected atoms)) :
    CheckedReply experiments bidirected atoms := by
  refine ⟨.failure (Classical.choice witness).toMeasurable, ?_, fun _ => witness⟩
  change false = true ↔ Accepts experiments bidirected atoms
  simp [rejected]

noncomputable def checkUnconditional (experiments : Experiment → List V)
    (bidirected : V → V → Prop) (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (guardWitness : InconsistentDistrictCounterpairs (Name := Name) (graph := graph) experiments bidirected)
    (atoms : Atoms) : CheckedReply experiments bidirected atoms := by
  classical
  by_cases impossible : Inconsistent atoms
  · exact ⟨.formula (factorExpressionOfInconsistent atoms experiments impossible),
      ⟨fun _ => Or.inl impossible, fun _ => rfl⟩, fun bad => by cases bad⟩
  by_cases unique : OneNodePerVariable (Normal(atoms))
  · by_cases guards : AllGuardsConsistent bidirected atoms
    · by_cases available : AllDistrictsAvailable experiments bidirected atoms
      · have runs (block : V → Prop) (district : District (ambient graph bidirected) (Nodes(atoms)) block) :
            ∃ q, (∀ x, block x → x ∈ experiments q) ∧ ∃ reductions,
              Run (ambient graph bidirected) (fun x => x ∈ experiments q) block true reductions := by
          obtain ⟨q, eligible, reductions, _, trace⟩ :=
            (supplied_intrinsic_iff_some_identify_success experiments (district_induces_district district)).mp
              (available block district)
          exact ⟨q, eligible, reductions, trace⟩
        exact ⟨.formula (factorExpressionOfAcceptedTraces atoms experiments
            (NamedLocalCriterion.finite_enumerated V) impossible unique guards runs),
          ⟨fun _ => Or.inr ⟨unique, guards, available⟩, fun _ => rfl⟩,
          fun bad => by cases bad⟩
      · have missing : ∃ block, District (ambient graph bidirected) (Nodes(atoms)) block ∧
            ¬ IsSuppliedIntrinsic graph bidirected experiments block := by
          by_contra absent
          exact available (fun block district => Classical.byContradiction fun missing =>
            absent ⟨block, district, missing⟩)
        have witnesses : Nonempty (FiniteCounterpair experiments bidirected atoms) := by
          obtain ⟨_, district, fails⟩ := missing
          exact unavailable_finite_counterpair atoms experiments impossible unique symmetric guards district fails
        exact failingReply experiments bidirected atoms
          (fun accepted => accepted.elim impossible (fun passed => available passed.2.2)) witnesses
    · have failure : ∃ block, District (ambient graph bidirected) (Nodes(atoms)) block ∧
          ¬ SymbolicallyConsistent (DAG(atoms)) block := by
        by_contra absent
        exact guards (fun block district => Classical.byContradiction fun bad =>
          absent ⟨block, district, bad⟩)
      have witnesses : Nonempty (FiniteCounterpair experiments bidirected atoms) := by
        obtain ⟨block, district, bad⟩ := failure
        exact guardWitness atoms impossible unique block district bad
      exact failingReply experiments bidirected atoms
        (fun accepted => accepted.elim impossible (fun passed => guards passed.2.1)) witnesses
  · exact failingReply experiments bidirected atoms
      (fun accepted => accepted.elim impossible (fun passed => unique passed.1))
      (repeatedCounterpair experiments bidirected atoms impossible unique)

theorem unconditional_checks_iff_measurable (experiments : Experiment → List V)
    (bidirected : V → V → Prop) (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (guardWitness : InconsistentDistrictCounterpairs (Name := Name) (graph := graph) experiments bidirected)
    (atoms : Atoms) :
    Accepts experiments bidirected atoms ↔ UniformMeasurableFactorIdentifiable experiments bidirected atoms := by
  let checked := checkUnconditional experiments bidirected symmetric guardWitness atoms
  exact checked.branch.symm.trans (reply_accepted_iff checked.reply)

theorem conditional_using_unconditional_checks (experiments : Experiment → List V)
    (bidirected : V → V → Prop) (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (guardWitness : InconsistentDistrictCounterpairs (Name := Name) (graph := graph) experiments bidirected)
    (outcome evidence : Atoms) :
    (conditionalOracleAnswer (fun atoms =>
      (checkUnconditional experiments bidirected symmetric guardWitness atoms).reply)
      symmetric outcome evidence).accepted = true ↔
        UniformMeasurableConditionalIdentifiable experiments bidirected outcome evidence :=
  total_abstract_oracle_sound_complete _ symmetric outcome evidence

#print axioms checkUnconditional
#print axioms unconditional_checks_iff_measurable
#print axioms conditional_using_unconditional_checks

end CtfLean.UnconditionalDecision
