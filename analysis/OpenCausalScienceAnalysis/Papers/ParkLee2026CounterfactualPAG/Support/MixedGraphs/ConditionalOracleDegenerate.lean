import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ConditionalOracleComposition
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RenamedNormalization

/-! The undefined, zero, and empty-product branches of the conditional
composition, on the same measurable model class as the oracle. -/

namespace CtfLean.UniformConditionalTheorem

open WorldTerms FiniteExogenous Congruence ComparisonCongruence
open UniformEvidenceReduction NamedDomainEnlargement MeasurableSCMCompression
open SymbolicFactorCancellation NormalizedFactorCancellation ComparisonResponsePredicates

variable {V : Type} {Name : V → Type} {graph : Graph V} {Experiment : Type}
variable {experiments : Experiment → List V} {bidirected : V → V → Prop}

local notation "Atoms" => List (TermAtom Name graph)
private abbrev Native (alphabet : NamedAlphabet Name) (graph : Graph V) (bidirected : V → V → Prop) :=
  PositiveSCM.{0,0} alphabet.carrier graph bidirected

theorem measurable_inconsistent_event_zero (alphabet : NamedAlphabet Name)
    (preserved : NamesPreserved alphabet) (model : Native alphabet graph bidirected)
    (atoms : Atoms) (inconsistent : Inconsistent atoms) :
    model.val.termMass (atoms.map (renameAtom alphabet.interpret)) = 0 := by
  unfold SCM.termMass SCM.eventMass MeasurableCompression.realMass
  have empty : {state : model.val.State | termEventHolds model.val.mechanism.toModel state
        (atoms.map (renameAtom alphabet.interpret))} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun state =>
      RenamedNormalization.inconsistent_renamed_event_impossible alphabet.interpret preserved
        model.val.mechanism.toModel state inconsistent)
  rw [empty]
  exact MeasureTheory.measureReal_empty

theorem measurable_evidence_undefined (alphabet : NamedAlphabet Name)
    (preserved : NamesPreserved alphabet) (model : Native alphabet graph bidirected)
    (evidence : Atoms) (inconsistent : Inconsistent evidence) :
    ¬ 0 < model.val.termMass (evidence.map (renameAtom alphabet.interpret)) := by
  rw [measurable_inconsistent_event_zero alphabet preserved model evidence inconsistent]
  exact lt_irrefl 0

noncomputable section
open Classical

def inconsistentJointExpression (outcome evidence : Atoms)
    (inconsistent : Inconsistent (outcome ++ evidence)) :
    ConditionalExpression experiments bidirected outcome evidence := by
  refine ⟨fun _ _ => 0, fun _ _ => 1, ?_⟩
  intro alphabet preserved model _positive
  refine ⟨zero_lt_one, ?_⟩
  unfold SCM.conditional
  rw [← List.map_append, measurable_inconsistent_event_zero alphabet preserved model _ inconsistent]
  simp

theorem conditional_expression_identifies {outcome evidence : Atoms}
    (expression : ConditionalExpression experiments bidirected outcome evidence) :
    UniformMeasurableConditionalIdentifiable experiments bidirected outcome evidence := by
  intro alphabet preserved first second firstDefined secondDefined agreement
  have firstCorrect := (expression.valid alphabet preserved first firstDefined).2
  have secondCorrect := (expression.valid alphabet preserved second secondDefined).2
  exact firstCorrect.symm.trans ((congrArg
    (fun data => expression.numerator alphabet data / expression.denominator alphabet data) agreement).trans
      secondCorrect)

theorem conditional_counterpair_refutes {outcome evidence : Atoms}
    (pair : ConditionalCounterpair experiments bidirected outcome evidence) :
    ¬ UniformMeasurableConditionalIdentifiable experiments bidirected outcome evidence :=
  fun identified => pair.contrast (identified pair.alphabet pair.preserved
    pair.firstDefined pair.secondDefined pair.agreement)

inductive ConditionalOracleAnswer (experiments : Experiment → List V)
    (bidirected : V → V → Prop) (outcome evidence : Atoms) where
  | undefined
      (noPositiveEvidence : ∀ alphabet : NamedAlphabet Name, NamesPreserved alphabet →
        ∀ model : Native alphabet graph bidirected,
          ¬ 0 < model.val.termMass (evidence.map (renameAtom alphabet.interpret)))
  | formula (expression : ConditionalExpression experiments bidirected outcome evidence)
  | failure (pair : ConditionalCounterpair experiments bidirected outcome evidence)

def ConditionalOracleAnswer.accepted {outcome evidence : Atoms} :
    ConditionalOracleAnswer experiments bidirected outcome evidence → Bool
  | .undefined _ => true
  | .formula _ => true
  | .failure _ => false

theorem conditional_answer_accepted_iff {outcome evidence : Atoms}
    (answer : ConditionalOracleAnswer experiments bidirected outcome evidence) :
    answer.accepted = true ↔ UniformMeasurableConditionalIdentifiable experiments bidirected outcome evidence := by
  cases answer with
  | undefined zero =>
    constructor
    · intro _ alphabet preserved first _ firstDefined _ _
      exact (zero alphabet preserved first firstDefined).elim
    · intro _
      rfl
  | formula expression =>
    exact ⟨fun _ => conditional_expression_identifies expression, fun _ => rfl⟩
  | failure pair =>
    constructor
    · intro impossible
      contradiction
    · intro identified
      exact (conditional_counterpair_refutes pair identified).elim

variable [Fintype V] [DecidableEq V] [∀ x, Fintype (Name x)]

/-- Undefined evidence and an inconsistent joint are decided before any
unconditional calls. An empty residual batch has empty products in the
formula branch. -/
def conditionalOracleAnswer
    (oracle : UnconditionalOracle (Name := Name) (graph := graph) experiments bidirected)
    (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (outcome evidence : Atoms) : ConditionalOracleAnswer experiments bidirected outcome evidence :=
  if evidenceInconsistent : Inconsistent evidence then
    .undefined (fun alphabet preserved model =>
      measurable_evidence_undefined alphabet preserved model evidence evidenceInconsistent)
  else if jointInconsistent : Inconsistent (outcome ++ evidence) then
    .formula (inconsistentJointExpression outcome evidence jointInconsistent)
  else if success : acceptedResiduals oracle (factorsOf bidirected (outcome ++ evidence))
      (factorsOf bidirected evidence) = true then
    .formula (composeResidualExpression oracle symmetric outcome evidence jointInconsistent evidenceInconsistent success)
  else
    .failure (Classical.choice (counterpair_of_not_uniform_conditional
      (fun identified => success ((oracle_conditional_acceptance_iff oracle symmetric outcome evidence
        jointInconsistent evidenceInconsistent).mpr identified))))

theorem total_abstract_oracle_sound_complete
    (oracle : UnconditionalOracle (Name := Name) (graph := graph) experiments bidirected)
    (symmetric : ∀ x y, bidirected x y → bidirected y x) (outcome evidence : Atoms) :
    (conditionalOracleAnswer oracle symmetric outcome evidence).accepted = true ↔
      UniformMeasurableConditionalIdentifiable experiments bidirected outcome evidence :=
  conditional_answer_accepted_iff _

theorem measurable_conditional_eq_one_of_empty_residuals
    (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (outcome evidence : Atoms) (jointConsistent : ¬ Inconsistent (outcome ++ evidence))
    (evidenceConsistent : ¬ Inconsistent evidence)
    (emptyNumerator : let left := factorsOf bidirected (outcome ++ evidence)
      let right := factorsOf bidirected evidence
      leftLabels left right - rightLabels left right = 0)
    (emptyDenominator : let left := factorsOf bidirected (outcome ++ evidence)
      let right := factorsOf bidirected evidence
      rightLabels left right - leftLabels left right = 0)
    (alphabet : NamedAlphabet Name) (preserved : NamesPreserved alphabet)
    (model : Native alphabet graph bidirected)
    (positive : 0 < model.val.termMass (evidence.map (renameAtom alphabet.interpret))) :
    model.val.conditional (outcome.map (renameAtom alphabet.interpret))
      (evidence.map (renameAtom alphabet.interpret)) = 1 := by
  have formula := (measurable_conditional_eq_residual_expression bidirected symmetric outcome evidence
    jointConsistent evidenceConsistent alphabet preserved model positive).2.2
  rw [emptyNumerator, emptyDenominator, factorProduct_zero, div_one] at formula
  exact formula

#print axioms measurable_inconsistent_event_zero
#print axioms total_abstract_oracle_sound_complete
#print axioms measurable_conditional_eq_one_of_empty_residuals

end
end CtfLean.UniformConditionalTheorem
