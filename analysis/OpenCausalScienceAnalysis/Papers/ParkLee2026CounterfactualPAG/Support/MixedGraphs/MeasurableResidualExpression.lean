import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.MeasurableUniformConditionalTheorem
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RenamedFactorProduct
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset

/-! The residual expression is valid on the original positive-evidence
domain of the query, including alphabets below the comparison threshold. -/

namespace CtfLean.UniformConditionalTheorem

open WorldTerms FiniteExogenous Congruence ComparisonCongruence RenamedFactorProduct
open TermRatioSemantics UniformEvidenceReduction NamedLocalCriterion MeasurableSCMCompression
open SymbolicFactorCancellation ComparisonResponsePredicates NormalizedFactorCancellation CompletedRatioCriterion

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Name : V → Type} [∀ v, Fintype (Name v)] {graph : Graph V}
variable {bidirected : V → V → Prop}

local notation "Atoms" => List (TermAtom Name graph)
private abbrev Native (alphabet : NamedAlphabet Name) (graph : Graph V) (bidirected : V → V → Prop) :=
  PositiveSCM.{0,0} alphabet.carrier graph bidirected

noncomputable section
open Classical

omit [∀ v, Fintype (Name v)] in
private theorem finite_factor_product (bidirected : V → V → Prop)
    (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (atoms : Atoms) (consistent : ¬ Inconsistent atoms) (alphabet : NamedAlphabet Name)
    (model : RealWeights.PositiveModel.{0,0} alphabet.carrier graph bidirected) :
    termProbability model (atoms.map (renameAtom alphabet.interpret)) =
      factorProduct (responseProbability model)
        ((factorsOf bidirected atoms).map (responsePredicate alphabet.interpret) :
          Multiset (ResponseState alphabet.carrier graph → Prop)) := by
  rw [predicates_of_factors]
  simpa only [factorProduct, Multiset.map_map, Function.comp_def, responseProbability,
    NamedNormalizedEventFactors.instantiatedBlock, ← termProbability_eq_table_event_mass, Finset.prod] using
    renamed_factor_probability_product atoms alphabet.interpret bidirected alphabet.reference
      consistent symmetric model

omit [∀ v, Fintype (Name v)] in
theorem measurable_factor_product (bidirected : V → V → Prop)
    (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (atoms : Atoms) (consistent : ¬ Inconsistent atoms) (alphabet : NamedAlphabet Name)
    (model : Native alphabet graph bidirected) :
    model.val.termMass (atoms.map (renameAtom alphabet.interpret)) =
      factorProduct model.val.responseLaw
        ((factorsOf bidirected atoms).map (responsePredicate alphabet.interpret) :
          Multiset (ResponseState alphabet.carrier graph → Prop)) := by
  let vertices := finite_enumerated V
  let domains := fun x => finite_enumerated (alphabet.carrier x)
  let finite := compress vertices domains alphabet.reference model
  have response : finiteResponseLaw finite = model.val.responseLaw :=
    compressed_responseLaw vertices domains alphabet.reference model
  have term : termProbability finite (atoms.map (renameAtom alphabet.interpret)) =
      model.val.termMass (atoms.map (renameAtom alphabet.interpret)) := by
    rw [← finiteResponseLaw_tableEvent, response, SCM.responseLaw_tableEvent]
  have factor := finite_factor_product bidirected symmetric atoms consistent alphabet finite
  rw [term, show responseProbability finite = model.val.responseLaw from response] at factor
  exact factor

/-- The probability evaluated from a model's law on the class of a
symbolic factor, on an alphabet preserving the original query names. -/
noncomputable def measurableLabelProbability (alphabet : NamedAlphabet Name)
    (preserved : NamesPreserved alphabet) (left right : List Atoms)
    (model : Native alphabet graph bidirected) (label : Label (left ++ right)) : ℝ :=
  model.val.responseLaw (interpret (left ++ right) alphabet.interpret
    (globally_preserves_collection alphabet preserved (left ++ right)) label)

omit [DecidableEq V] in

theorem measurableLabelProbability_nonnegative (alphabet : NamedAlphabet Name)
    (preserved : NamesPreserved alphabet) (left right : List Atoms)
    (model : Native alphabet graph bidirected) (label : Label (left ++ right)) :
    0 ≤ measurableLabelProbability alphabet preserved left right model label :=
  MeasureTheory.measureReal_nonneg

private theorem factorProduct_read {Symbol Predicate : Type}
    (read : Symbol → Predicate) (probability : Predicate → ℝ)
    (symbols : Multiset Symbol) (actual : Multiset Predicate)
    (mapEq : symbols.map read = actual) :
    factorProduct probability actual = factorProduct (probability ∘ read) symbols := by
  rw [← mapEq]
  simp only [factorProduct, Multiset.map_map]

/-- The numerator and denominator use the same interpretation of each
common label. The products are valid without a large-domain premise. -/
theorem measurable_symbolic_factor_products (bidirected : V → V → Prop)
    (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (outcome evidence : Atoms) (jointConsistent : ¬ Inconsistent (outcome ++ evidence))
    (evidenceConsistent : ¬ Inconsistent evidence) (alphabet : NamedAlphabet Name)
    (preserved : NamesPreserved alphabet) (model : Native alphabet graph bidirected) :
    let left := factorsOf bidirected (outcome ++ evidence)
    let right := factorsOf bidirected evidence
    let probability := measurableLabelProbability alphabet preserved left right model
    (model.val.termMass ((outcome ++ evidence).map (renameAtom alphabet.interpret)) =
      factorProduct probability (leftLabels left right)) ∧
    (model.val.termMass (evidence.map (renameAtom alphabet.interpret)) =
      factorProduct probability (rightLabels left right)) := by
  dsimp only
  let left := factorsOf bidirected (outcome ++ evidence)
  let right := factorsOf bidirected evidence
  let valid := globally_preserves_collection alphabet preserved (left ++ right)
  let read := interpret (left ++ right) alphabet.interpret valid
  have readLeft := map_labels (left ++ right) left (fun _ => List.mem_append_left right)
    alphabet.interpret valid
  have readRight := map_labels (left ++ right) right (fun _ => List.mem_append_right left)
    alphabet.interpret valid
  exact ⟨(measurable_factor_product bidirected symmetric (outcome ++ evidence) jointConsistent
      alphabet model).trans (factorProduct_read read model.val.responseLaw _ _ readLeft),
    (measurable_factor_product bidirected symmetric evidence evidenceConsistent
      alphabet model).trans (factorProduct_read read model.val.responseLaw _ _ readRight)⟩

/-- On the original positive-evidence region, every denominator factor
that remains after cancellation is positive, the denominator product is
positive, and the residual quotient equals the native conditional value. -/
theorem measurable_conditional_eq_residual_expression (bidirected : V → V → Prop)
    (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (outcome evidence : Atoms) (jointConsistent : ¬ Inconsistent (outcome ++ evidence))
    (evidenceConsistent : ¬ Inconsistent evidence) (alphabet : NamedAlphabet Name)
    (preserved : NamesPreserved alphabet) (model : Native alphabet graph bidirected)
    (positive : 0 < model.val.termMass (evidence.map (renameAtom alphabet.interpret))) :
    let left := factorsOf bidirected (outcome ++ evidence)
    let right := factorsOf bidirected evidence
    let probability := measurableLabelProbability alphabet preserved left right model
    (∀ label ∈ rightLabels left right - leftLabels left right, 0 < probability label) ∧
    (0 < factorProduct probability (rightLabels left right - leftLabels left right)) ∧
    model.val.conditional (outcome.map (renameAtom alphabet.interpret))
      (evidence.map (renameAtom alphabet.interpret)) =
      factorProduct probability (leftLabels left right - rightLabels left right) /
        factorProduct probability (rightLabels left right - leftLabels left right) := by
  let left := factorsOf bidirected (outcome ++ evidence)
  let right := factorsOf bidirected evidence
  let probability := measurableLabelProbability alphabet preserved left right model
  have products := measurable_symbolic_factor_products bidirected symmetric outcome evidence
    jointConsistent evidenceConsistent alphabet preserved model
  have evidencePositive : 0 < factorProduct probability (rightLabels left right) :=
    products.2 ▸ positive
  have each (label : Label (left ++ right))
      (member : label ∈ rightLabels left right - leftLabels left right) : 0 < probability label := by
    have nonnegative : 0 ≤ probability label :=
      measurableLabelProbability_nonnegative alphabet preserved left right model label
    apply lt_of_le_of_ne nonnegative
    intro zero
    have listed := Multiset.mem_of_le (Multiset.sub_le_self (rightLabels left right) (leftLabels left right)) member
    have inProduct : (0 : ℝ) ∈ (rightLabels left right).map probability :=
      Multiset.mem_map.mpr ⟨label, listed, zero.symm⟩
    exact (ne_of_gt evidencePositive) (Multiset.prod_eq_zero inProduct)
  refine ⟨each, ?_, ?_⟩
  · apply Multiset.prod_pos
    intro mass member
    obtain ⟨label, listed, rfl⟩ := Multiset.mem_map.mp member
    exact each label listed
  · have leftSplit := product_inter_mul_sub probability (leftLabels left right) (rightLabels left right)
    have rightSplit := product_inter_mul_sub probability (rightLabels left right) (leftLabels left right)
    rw [Multiset.inter_comm (rightLabels left right) (leftLabels left right)] at rightSplit
    have commonNonzero : factorProduct probability (leftLabels left right ∩ rightLabels left right) ≠ 0 := by
      intro vanishes
      rw [rightSplit, vanishes, zero_mul] at evidencePositive
      exact (lt_irrefl 0) evidencePositive
    unfold SCM.conditional
    rw [← List.map_append, products.1, products.2, leftSplit, rightSplit]
    exact CtfLean.cancel_common_factor _ _ _ commonNonzero

#print axioms measurable_factor_product
#print axioms measurable_symbolic_factor_products
#print axioms measurable_conditional_eq_residual_expression

end
end CtfLean.UniformConditionalTheorem
