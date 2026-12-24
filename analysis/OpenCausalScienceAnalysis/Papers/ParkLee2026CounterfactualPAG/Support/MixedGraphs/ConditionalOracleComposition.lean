import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.MeasurableResidualExpression
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.UniformFactorRepresentation

/-! An abstract unconditional call either supplies a verified data-only
expression or an actual countermodel pair on a factor-admissible alphabet. -/

namespace CtfLean.UniformConditionalTheorem

open WorldTerms FiniteExogenous Congruence ComparisonCongruence
open UniformEvidenceReduction NamedDomainEnlargement MeasurableSCMCompression
open SymbolicFactorCancellation NormalizedFactorCancellation ComparisonResponsePredicates

variable {V : Type} {Name : V → Type} {graph : Graph V} {Experiment : Type}

local notation "Atoms" => List (TermAtom Name graph)
private abbrev NativeModel (alphabet : NamedAlphabet Name) (graph : Graph V)
    (bidirected : V → V → Prop) := PositiveSCM.{0,0} alphabet.carrier graph bidirected

abbrev SourceData (alphabet : NamedAlphabet Name) (Experiment : Type) :=
  Experiment → Valuation alphabet.carrier → ℝ

structure FactorExpression (experiments : Experiment → List V)
    (bidirected : V → V → Prop) (atoms : Atoms) where
  evaluate : (alphabet : NamedAlphabet Name) → SourceData alphabet Experiment → ℝ
  valid : ∀ alphabet, FactorNamesAreDistinct atoms alphabet.interpret →
    ∀ m : NativeModel alphabet graph bidirected,
      evaluate alphabet (m.val.supplied experiments) = m.val.termMass (atoms.map (renameAtom alphabet.interpret))

structure FactorCounterpair (experiments : Experiment → List V)
    (bidirected : V → V → Prop) (atoms : Atoms) where
  alphabet : NamedAlphabet Name
  preserved : FactorNamesAreDistinct atoms alphabet.interpret
  first : NativeModel alphabet graph bidirected
  second : NativeModel alphabet graph bidirected
  agreement : first.val.supplied experiments = second.val.supplied experiments
  contrast : first.val.termMass (atoms.map (renameAtom alphabet.interpret)) ≠
    second.val.termMass (atoms.map (renameAtom alphabet.interpret))

inductive FactorOracleResult (experiments : Experiment → List V)
    (bidirected : V → V → Prop) (atoms : Atoms) where
  | formula : FactorExpression experiments bidirected atoms → FactorOracleResult experiments bidirected atoms
  | failure : FactorCounterpair experiments bidirected atoms → FactorOracleResult experiments bidirected atoms

/-- Calls use the same symbolic name types and named-alphabet universe as
the conditional theorem. Only names occurring in the call must be distinct. -/
abbrev UnconditionalOracle (experiments : Experiment → List V) (bidirected : V → V → Prop) :=
  (atoms : Atoms) → FactorOracleResult experiments bidirected atoms

def FactorOracleResult.accepted {experiments : Experiment → List V} {bidirected : V → V → Prop}
    {atoms : Atoms} : FactorOracleResult experiments bidirected atoms → Bool
  | .formula _ => true
  | .failure _ => false

def FactorOracleResult.expression {experiments : Experiment → List V} {bidirected : V → V → Prop}
    {atoms : Atoms} (result : FactorOracleResult experiments bidirected atoms)
    (accepted : result.accepted = true) : FactorExpression experiments bidirected atoms := by
  cases result with
  | formula expression => exact expression
  | failure witness => contradiction

theorem reply_accepted_iff {experiments : Experiment → List V} {bidirected : V → V → Prop}
    {atoms : Atoms} (reply : FactorOracleResult experiments bidirected atoms) :
    reply.accepted = true ↔ UniformMeasurableFactorIdentifiable experiments bidirected atoms := by
  cases reply with
  | formula expression =>
    constructor
    · intro _ alphabet preserved first second _ _ agreement
      exact (expression.valid alphabet preserved first).symm.trans
        ((congrArg (expression.evaluate alphabet) agreement).trans (expression.valid alphabet preserved second))
    · intro _
      rfl
  | failure witness =>
    constructor
    · intro impossible
      contradiction
    · intro h
      exact (witness.contrast (h witness.alphabet witness.preserved
        (m₁ := witness.first) (m₂ := witness.second) trivial trivial witness.agreement)).elim

variable [Fintype V] [∀ x, Fintype (Name x)]

noncomputable section
open Classical

def residualLabels (left right : List Atoms) : Multiset (Label (left ++ right)) :=
  (leftLabels left right - rightLabels left right) + (rightLabels left right - leftLabels left right)

def acceptedResiduals {experiments : Experiment → List V} {bidirected : V → V → Prop}
    (oracle : UnconditionalOracle (Name := Name) (graph := graph) experiments bidirected) (left right : List Atoms) : Bool :=
  (residualLabels left right).toList.all (fun label =>
    (oracle (representative (left ++ right) label).val).accepted)

private theorem accepted_iff_all_replies {experiments : Experiment → List V} {bidirected : V → V → Prop}
    (oracle : UnconditionalOracle (Name := Name) (graph := graph) experiments bidirected) (left right : List Atoms) :
    acceptedResiduals oracle left right = true ↔
      ∀ label ∈ residualLabels left right, (oracle (representative (left ++ right) label).val).accepted = true := by
  simp only [acceptedResiduals, List.all_eq_true, Multiset.mem_toList]

theorem accepted_iff_all_residual_factors {experiments : Experiment → List V} {bidirected : V → V → Prop}
    (oracle : UnconditionalOracle (Name := Name) (graph := graph) experiments bidirected) (left right : List Atoms) :
    acceptedResiduals oracle left right = true ↔
      EveryMeasurableResidualFactorIdentifiable experiments bidirected left right := by
  rw [accepted_iff_all_replies]
  constructor
  · intro accepted factor symbol survives
    have member : symbol ∈ residualLabels left right := Multiset.mem_add.mpr survives
    exact (uniform_measurable_factor_equivalent_iff experiments bidirected
      (equivalent_to_representative (left ++ right) factor)).mp
        ((reply_accepted_iff _).mp (accepted symbol member))
  · intro allFactors symbol member
    let factor := representative (left ++ right) symbol
    have hasLabel : Quotient.mk (factorSetoid (left ++ right)) factor = symbol :=
      representative_has_label (left ++ right) symbol
    have survives : Quotient.mk (factorSetoid (left ++ right)) factor ∈ leftLabels left right - rightLabels left right ∨
        Quotient.mk (factorSetoid (left ++ right)) factor ∈ rightLabels left right - leftLabels left right := by
      rw [hasLabel]
      exact Multiset.mem_add.mp member
    exact (reply_accepted_iff _).mpr (allFactors factor survives)

section Composition

variable [DecidableEq V] {experiments : Experiment → List V} {bidirected : V → V → Prop}

structure ConditionalExpression (experiments : Experiment → List V)
    (bidirected : V → V → Prop) (outcome evidence : Atoms) where
  numerator : (alphabet : NamedAlphabet Name) → SourceData alphabet Experiment → ℝ
  denominator : (alphabet : NamedAlphabet Name) → SourceData alphabet Experiment → ℝ
  valid : ∀ alphabet, NamesPreserved alphabet → ∀ m : NativeModel alphabet graph bidirected,
    0 < m.val.termMass (evidence.map (renameAtom alphabet.interpret)) →
    0 < denominator alphabet (m.val.supplied experiments) ∧
      numerator alphabet (m.val.supplied experiments) / denominator alphabet (m.val.supplied experiments) =
        m.val.conditional (outcome.map (renameAtom alphabet.interpret)) (evidence.map (renameAtom alphabet.interpret))

structure ConditionalCounterpair (experiments : Experiment → List V)
    (bidirected : V → V → Prop) (outcome evidence : Atoms) where
  alphabet : NamedAlphabet Name
  preserved : NamesPreserved alphabet
  first : NativeModel alphabet graph bidirected
  second : NativeModel alphabet graph bidirected
  agreement : first.val.supplied experiments = second.val.supplied experiments
  firstDefined : 0 < first.val.termMass (evidence.map (renameAtom alphabet.interpret))
  secondDefined : 0 < second.val.termMass (evidence.map (renameAtom alphabet.interpret))
  contrast : first.val.conditional (outcome.map (renameAtom alphabet.interpret))
      (evidence.map (renameAtom alphabet.interpret)) ≠
    second.val.conditional (outcome.map (renameAtom alphabet.interpret))
      (evidence.map (renameAtom alphabet.interpret))

omit [Fintype V] [DecidableEq V] [∀ x, Fintype (Name x)] in

theorem counterpair_of_not_uniform_conditional {outcome evidence : Atoms}
    (notIdentified : ¬ UniformMeasurableConditionalIdentifiable experiments bidirected outcome evidence) :
    Nonempty (ConditionalCounterpair experiments bidirected outcome evidence) := by
  by_contra absent
  apply notIdentified
  intro alphabet preserved first second firstPositive secondPositive common
  by_contra contrast
  exact absent ⟨⟨alphabet, preserved, first, second, common, firstPositive, secondPositive, contrast⟩⟩

private def residualEvaluate (oracle : UnconditionalOracle (Name := Name) (graph := graph) experiments bidirected)
    (left right : List Atoms) (accepted : acceptedResiduals oracle left right = true)
    (alphabet : NamedAlphabet Name) (data : SourceData alphabet Experiment)
    (label : Label (left ++ right)) : ℝ :=
  if member : label ∈ residualLabels left right then
    let factor := representative (left ++ right) label
    let answer := oracle factor.val
    (answer.expression ((accepted_iff_all_replies oracle left right).mp accepted label member)).evaluate alphabet data
  else 1

omit [DecidableEq V] in

private theorem residualEvaluate_correct
    (oracle : UnconditionalOracle (Name := Name) (graph := graph) experiments bidirected)
    (left right : List Atoms) (accepted : acceptedResiduals oracle left right = true)
    (alphabet : NamedAlphabet Name) (preserved : NamesPreserved alphabet)
    (model : NativeModel alphabet graph bidirected) (label : Label (left ++ right))
    (member : label ∈ residualLabels left right) :
    residualEvaluate oracle left right accepted alphabet (model.val.supplied experiments) label =
      measurableLabelProbability alphabet preserved left right model label := by
  unfold residualEvaluate
  rw [dite_eq_left member]
  let factor := representative (left ++ right) label
  let answer := oracle factor.val
  have specification := (answer.expression ((accepted_iff_all_replies oracle left right).mp accepted label member)).valid
    alphabet (fun x _ _ _ _ same => preserved x same) model
  let valid := globally_preserves_collection alphabet preserved (left ++ right)
  let interpretLabel := interpret (left ++ right) alphabet.interpret valid
  have meaning : interpretLabel label = responsePredicate alphabet.interpret factor.val :=
    (congrArg interpretLabel (representative_has_label (left ++ right) label)).symm.trans
      (interpret_label (left ++ right) alphabet.interpret valid factor.val factor.property)
  exact specification.trans ((SCM.responseLaw_tableEvent model.val _).symm.trans
    (congrArg model.val.responseLaw meaning.symm))

private theorem factorProduct_congr_on {A : Type} (labels : Multiset A)
    (left right : A → ℝ) (agreement : ∀ a ∈ labels, left a = right a) :
    factorProduct left labels = factorProduct right labels := by
  induction labels using Multiset.induction_on with
  | empty => simp
  | cons a rest ih =>
    rw [factorProduct_cons, factorProduct_cons, agreement a (Multiset.mem_cons_self _ _)]
    exact congrArg (fun x => right a * x)
      (ih (fun b hb => agreement b (Multiset.mem_cons_of_mem hb)))

/-- The success expression uses the oracle's returned expressions, their
multiplicities, the named alphabet, and the supplied data. -/
def composeResidualExpression (oracle : UnconditionalOracle (Name := Name) (graph := graph) experiments bidirected)
    (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (outcome evidence : Atoms) (jointConsistent : ¬ Inconsistent (outcome ++ evidence))
    (evidenceConsistent : ¬ Inconsistent evidence)
    (accepted : acceptedResiduals oracle (factorsOf bidirected (outcome ++ evidence))
      (factorsOf bidirected evidence) = true) : ConditionalExpression experiments bidirected outcome evidence := by
  let left := factorsOf bidirected (outcome ++ evidence)
  let right := factorsOf bidirected evidence
  let numeratorLabels := leftLabels left right - rightLabels left right
  let denominatorLabels := rightLabels left right - leftLabels left right
  let estimates (alphabet : NamedAlphabet Name) (data : SourceData alphabet Experiment) :=
    residualEvaluate oracle left right accepted alphabet data
  refine ⟨fun alphabet data => factorProduct (estimates alphabet data) numeratorLabels,
    fun alphabet data => factorProduct (estimates alphabet data) denominatorLabels, ?_⟩
  intro alphabet preserved model positive
  let probability := measurableLabelProbability alphabet preserved left right model
  let evaluated := estimates alphabet (model.val.supplied experiments)
  have numerator := factorProduct_congr_on numeratorLabels evaluated probability (fun label member =>
    residualEvaluate_correct oracle left right accepted alphabet preserved model label
      (Multiset.mem_add.mpr (Or.inl member)))
  have denominator := factorProduct_congr_on denominatorLabels evaluated probability (fun label member =>
    residualEvaluate_correct oracle left right accepted alphabet preserved model label
      (Multiset.mem_add.mpr (Or.inr member)))
  have actual := measurable_conditional_eq_residual_expression bidirected symmetric outcome evidence
    jointConsistent evidenceConsistent alphabet preserved model positive
  change 0 < factorProduct evaluated denominatorLabels ∧
    factorProduct evaluated numeratorLabels / factorProduct evaluated denominatorLabels = _
  rw [numerator, denominator]
  exact ⟨actual.2.1, actual.2.2.symm⟩

theorem oracle_conditional_acceptance_iff
    (oracle : UnconditionalOracle (Name := Name) (graph := graph) experiments bidirected)
    (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (outcome evidence : Atoms) (jointConsistent : ¬ Inconsistent (outcome ++ evidence))
    (evidenceConsistent : ¬ Inconsistent evidence) :
    acceptedResiduals oracle (factorsOf bidirected (outcome ++ evidence)) (factorsOf bidirected evidence) = true ↔
      UniformMeasurableConditionalIdentifiable experiments bidirected outcome evidence :=
  (accepted_iff_all_residual_factors oracle _ _).trans
    (graph_uniform_measurable_conditional_reduction experiments bidirected symmetric outcome evidence jointConsistent
      evidenceConsistent).symm

/-- Under the oracle contract a successful finite batch yields a valid
expression, and a negative batch gives a pair defined on the original evidence. -/
theorem abstract_oracle_sound_complete
    (oracle : UnconditionalOracle (Name := Name) (graph := graph) experiments bidirected)
    (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (outcome evidence : Atoms) (jointConsistent : ¬ Inconsistent (outcome ++ evidence))
    (evidenceConsistent : ¬ Inconsistent evidence) :
    let accepted := acceptedResiduals oracle (factorsOf bidirected (outcome ++ evidence)) (factorsOf bidirected evidence)
    (accepted = true ↔ UniformMeasurableConditionalIdentifiable experiments bidirected outcome evidence) ∧
      (accepted = true → Nonempty (ConditionalExpression experiments bidirected outcome evidence)) ∧
      (accepted = false → Nonempty (ConditionalCounterpair experiments bidirected outcome evidence)) := by
  dsimp only
  have criterion := oracle_conditional_acceptance_iff oracle symmetric outcome evidence jointConsistent evidenceConsistent
  exact ⟨criterion, fun valid => ⟨composeResidualExpression oracle symmetric
    outcome evidence jointConsistent evidenceConsistent valid⟩,
    fun failure => counterpair_of_not_uniform_conditional (fun identified => by
      have success := criterion.mpr identified
      rw [failure] at success
      contradiction)⟩

end Composition

#print axioms accepted_iff_all_residual_factors
#print axioms composeResidualExpression
#print axioms abstract_oracle_sound_complete

end
end CtfLean.UniformConditionalTheorem
