import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CompletedSCMCoordinates
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.DeterministicResponsePolynomials
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CoprimeReduction

/-! The fixed-domain conditional ratio criterion in the actual completed
coordinates. The denominator retains the domain of the original evidence. -/

namespace CtfLean.CompletedRatioCriterion

open WorldTerms KernelSemantics KernelFactorization FiniteExogenous
open CombinatorialCumulants CompleteMomentLabels EvidenceMixedMoments
open FiniteRealCompression ResponseEventPolynomials GraphSupportedCumulants OpenControlledSCMs
open SourceCoordinates IntrinsicSource SourceTauCoordinates
open CompletedSCMCoordinates CompleteControlledCoordinates ControlledTau
open DeterministicResponsePolynomials CoprimeReduction

variable {V : Type} [Fintype V] [DecidableEq V] {Experiment : Type}
variable {Value : V → Type} {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]

private abbrev RealSCM (values : V → Type) (g : WorldTerms.Graph V) (bi : V → V → Prop) :=
  RealWeights.PositiveModel.{0, 0} values g bi

local notation "SCM" => RealSCM Value graph bidirected
local notation "Coordinate" => CompleteKey (admissible := Connected bidirected) (graph := graph)

noncomputable def responseProbability (m : SCM) (event : ResponseState Value graph → Prop) : ℝ :=
  mass m.law (fun state => event (responseState m.mechanism.toModel state))

noncomputable def fullEventPolynomial (reference : Valuation Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (event : ResponseState Value graph → Prop) : MvPolynomial (Coordinate reference) ℝ :=
  completedPolynomialEquiv reference different (singletonBaseline (Value := Value))
    (eventPolynomial reference bidirected event)

theorem response_probability_eq_completed_eval (reference : Valuation Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (m : SCM) (event : ResponseState Value graph → Prop) :
    responseProbability m event =
      MvPolynomial.eval (modelCoordinates reference different m)
        (fullEventPolynomial (bidirected := bidirected) reference different event) := by
  let compressed := compress m
  let theta := connectedCumulants bidirected reference compressed
  let primal (v : V) := UniformCenteredBasis.primal (K := ℝ)
    (fun _ : ParentValues Value graph v => reference v)
  let family : Family (ControlledCumulantMap.Basis (graph := graph) reference) ℝ :=
    centeredMoment bidirected compressed primal
  have support : cumulants family = zeroExtend theta :=
    centered_cumulants_zeroExtend compressed primal
  have initial : HasCumulants family (cumulants family) :=
    cumulants_spec (Basis := ControlledCumulantMap.Basis (graph := graph) reference) (K := ℝ) family
  have moments : HasCumulants family (zeroExtend theta) :=
    Eq.mp (congrArg (HasCumulants family) support) initial
  calc
    _ = responseProbability compressed event := (congrFun (response_table_law_eq m) event).symm
    _ = MvPolynomial.eval theta (eventPolynomial reference bidirected event) :=
      event_mass_eq_eval reference compressed theta moments event
    _ = _ := by
      unfold fullEventPolynomial modelCoordinates
      rw [eval_completedPolynomialEquiv, Equiv.symm_apply_apply]

/-- A residual coordinate is unavailable. A joint-cell coordinate is
available exactly when its block is intrinsic in a supplied experiment. -/
def IsAvailable (experimentNodes : Experiment → List V) (reference : Valuation Value) :
    Coordinate reference → Prop
  | Sum.inl i => IsSuppliedIntrinsic graph bidirected experimentNodes (fun v => v ∈ i.1.val)
  | Sum.inr _ => False

omit [∀ v, DecidableEq (ResponseTable Value graph v)] in
theorem inl_cell_iff_available (experimentNodes : Experiment → List V)
    (reference : ReferenceValues Value) (i : Coordinate reference.reference) :
    (∃ cell : RealWeights.IntrinsicCell graph bidirected experimentNodes reference,
      Sum.inl (cellKey cell) = i) ↔ IsAvailable experimentNodes reference.reference i := by
  cases i with
  | inl k =>
    simpa only [Sum.inl.injEq, IsAvailable] using
      (available_tau_keys_iff (experimentNodes := experimentNodes) k)
  | inr k =>
    change (∃ cell : RealWeights.IntrinsicCell graph bidirected experimentNodes reference,
      Sum.inl (cellKey cell) = Sum.inr k) ↔ False
    constructor
    · rintro ⟨_, impossible⟩
      cases impossible
    · exact False.elim

theorem completed_polynomial_ratio_identifiable_iff
    (experimentNodes : Experiment → List V) (vertices : Enumerated V)
    (reference : ReferenceValues Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v))
    (common numerator denominator : MvPolynomial (Coordinate reference.reference) ℝ)
    (nonzeroNumerator : numerator ≠ 0) (nonzeroDenominator : common * denominator ≠ 0)
    (coprime : IsRelPrime numerator denominator) :
    CtfLean.Identifiable (RealWeights.supplied experimentNodes)
      (fun (m : SCM) =>
        MvPolynomial.eval (modelCoordinates reference.reference different m) (common * denominator) ≠ 0)
      (fun m => MvPolynomial.eval (modelCoordinates reference.reference different m)
        (common * numerator) /
          MvPolynomial.eval (modelCoordinates reference.reference different m) (common * denominator)) ↔
      (∀ i ∈ numerator.vars, IsAvailable experimentNodes reference.reference i) ∧
      (∀ i ∈ denominator.vars, IsAvailable experimentNodes reference.reference i) := by
  classical
  obtain ⟨region, openRegion, central, realization⟩ :=
    open_realized_completed_coordinates (graph := graph) reference.reference different symmetric at_least_two
  let key (cell : RealWeights.IntrinsicCell graph bidirected experimentNodes reference) :
      Coordinate reference.reference := Sum.inl (cellKey cell)
  have correctCells (m : SCM) (cell : RealWeights.IntrinsicCell graph bidirected experimentNodes reference) :
      RealWeights.intrinsicCells m cell = modelCoordinates reference.reference different m (key cell) :=
    (intrinsic_cell_eq_tau m cell).trans (modelCoordinates_inl reference.reference different m (cellKey cell)).symm
  have criterion := RealWeights.original_ratio_identifiable_iff_reduced_support experimentNodes vertices reference
    key (modelCoordinates reference.reference different) correctCells nonzeroNumerator nonzeroDenominator coprime
    (region := region) ⟨_, central⟩ openRegion realization
  simpa only [key, inl_cell_iff_available] using criterion

theorem response_probability_identifiable_iff
    (experimentNodes : Experiment → List V) (vertices : Enumerated V)
    (reference : ReferenceValues Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v))
    (event : ResponseState Value graph → Prop) :
    CtfLean.Identifiable (RealWeights.supplied experimentNodes) (fun (_ : SCM) => True)
      (fun m => responseProbability m event) ↔
      ∀ i ∈ (fullEventPolynomial (bidirected := bidirected) reference.reference different event).vars,
        IsAvailable experimentNodes reference.reference i := by
  let p := fullEventPolynomial (bidirected := bidirected) reference.reference different event
  have evaluates (m : SCM) : responseProbability m event =
      MvPolynomial.eval (modelCoordinates reference.reference different m) p :=
    response_probability_eq_completed_eval reference.reference different m event
  by_cases zero : p = 0
  · have ident : CtfLean.Identifiable (RealWeights.supplied experimentNodes) (fun (_ : SCM) => True)
        (fun m => responseProbability m event) := by
      intro first second _ _ _
      change responseProbability first event = responseProbability second event
      rw [evaluates, evaluates, zero, map_zero, map_zero]
    change _ ↔ ∀ i ∈ p.vars, _
    simp [zero, ident]
  · have ratio := completed_polynomial_ratio_identifiable_iff experimentNodes vertices reference different
      symmetric at_least_two 1 p 1 zero (by simp) isRelPrime_one_right
    have domain : (fun (_ : SCM) => (1 : ℝ) ≠ 0) = (fun _ => True) := by
      funext m
      exact propext (iff_true_intro one_ne_zero)
    simpa only [one_mul, map_one, div_one, domain, MvPolynomial.vars_one, Finset.notMem_empty,
      false_implies, implies_true, and_true, ← evaluates] using ratio

/-- The actual conditional probability is identifiable exactly when the
support of its reduced numerator and denominator uses available joint cells.
The polynomial factorization of the original numerator and evidence is
supplied explicitly. -/
theorem fixed_domain_response_ratio_identifiable_iff
    (experimentNodes : Experiment → List V) (vertices : Enumerated V)
    (reference : ReferenceValues Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v))
    (outcome evidence : ResponseState Value graph → Prop)
    (common numerator denominator : MvPolynomial (Coordinate reference.reference) ℝ)
    (factorNumerator : fullEventPolynomial (bidirected := bidirected) reference.reference different
      (fun tables => outcome tables ∧ evidence tables) = common * numerator)
    (factorEvidence : fullEventPolynomial (bidirected := bidirected) reference.reference different
      evidence = common * denominator)
    (nonzeroNumerator : numerator ≠ 0) (nonzeroEvidence : common * denominator ≠ 0)
    (coprime : IsRelPrime numerator denominator) :
    CtfLean.Identifiable (RealWeights.supplied experimentNodes)
      (fun (m : SCM) => responseProbability m evidence ≠ 0)
      (fun m => responseProbability m (fun tables => outcome tables ∧ evidence tables) /
        responseProbability m evidence) ↔
      (∀ i ∈ numerator.vars, IsAvailable experimentNodes reference.reference i) ∧
      (∀ i ∈ denominator.vars, IsAvailable experimentNodes reference.reference i) := by
  have targetEq (m : SCM) :=
    response_probability_eq_completed_eval reference.reference different m (fun tables => outcome tables ∧ evidence tables)
  have evidenceEq (m : SCM) :=
    response_probability_eq_completed_eval reference.reference different m evidence
  have numeratorEq (m : SCM) : responseProbability m (fun tables => outcome tables ∧ evidence tables) =
      MvPolynomial.eval (modelCoordinates reference.reference different m) (common * numerator) :=
    (targetEq m).trans (congrArg _ factorNumerator)
  have denominatorEq (m : SCM) : responseProbability m evidence =
      MvPolynomial.eval (modelCoordinates reference.reference different m) (common * denominator) :=
    (evidenceEq m).trans (congrArg _ factorEvidence)
  have criterion := completed_polynomial_ratio_identifiable_iff experimentNodes vertices reference different
    symmetric at_least_two common numerator denominator nonzeroNumerator nonzeroEvidence coprime
  simpa only [← numeratorEq, ← denominatorEq] using criterion

theorem fixed_domain_response_ratio_reduced
    (experimentNodes : Experiment → List V) (vertices : Enumerated V)
    (reference : ReferenceValues Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v))
    (outcome evidence : ResponseState Value graph → Prop)
    (nonempty : ∃ tables, outcome tables ∧ evidence tables) :
    ∃ common numerator denominator : MvPolynomial (Coordinate reference.reference) ℝ,
      fullEventPolynomial (bidirected := bidirected) reference.reference different
          (fun tables => outcome tables ∧ evidence tables) = common * numerator ∧
      fullEventPolynomial (bidirected := bidirected) reference.reference different evidence =
          common * denominator ∧ IsRelPrime numerator denominator ∧
      (CtfLean.Identifiable (RealWeights.supplied experimentNodes)
        (fun (m : SCM) => 0 < responseProbability m evidence)
        (fun m => responseProbability m (fun tables => outcome tables ∧ evidence tables) /
          responseProbability m evidence) ↔
        (∀ i ∈ numerator.vars, IsAvailable experimentNodes reference.reference i) ∧
        (∀ i ∈ denominator.vars, IsAvailable experimentNodes reference.reference i)) := by
  let p := fullEventPolynomial (bidirected := bidirected) reference.reference different
    (fun tables => outcome tables ∧ evidence tables)
  let q := fullEventPolynomial (bidirected := bidirected) reference.reference different evidence
  let chart := completedPolynomialEquiv (admissible := Connected bidirected) (graph := graph)
    reference.reference different (singletonBaseline (Value := Value))
  have pNonzero : p ≠ 0 := by
    intro zero
    have raw := eventPolynomial_ne_zero_of_nonempty reference.reference bidirected
      (fun tables => outcome tables ∧ evidence tables) nonempty
    exact raw (chart.injective (zero.trans (map_zero chart).symm))
  have qNonzero : q ≠ 0 := by
    intro zero
    have evidenceNonempty : ∃ tables, evidence tables := by
      obtain ⟨tables, _, supported⟩ := nonempty
      exact ⟨tables, supported⟩
    have raw := eventPolynomial_ne_zero_of_nonempty reference.reference bidirected evidence evidenceNonempty
    exact raw (chart.injective (zero.trans (map_zero chart).symm))
  obtain ⟨common, numerator, denominator, factorNumerator, factorEvidence, nzN, nzE, coprime⟩ :=
    exists_reduced_polynomial_pair p q pNonzero qNonzero
  refine ⟨common, numerator, denominator, factorNumerator, factorEvidence, coprime, ?_⟩
  have domain :
      (fun (m : SCM) => 0 < responseProbability m evidence) =
        (fun m => responseProbability m evidence ≠ 0) := by
    funext m
    apply propext
    exact ⟨ne_of_gt, fun nz => lt_of_le_of_ne
      ((FiniteEventSums.finiteProbability m.law).nonnegative _) nz.symm⟩
  rw [domain]
  exact fixed_domain_response_ratio_identifiable_iff experimentNodes vertices reference different
    symmetric at_least_two outcome evidence common numerator denominator factorNumerator factorEvidence nzN nzE coprime

#print axioms fixed_domain_response_ratio_reduced
#print axioms response_probability_eq_completed_eval
#print axioms completed_polynomial_ratio_identifiable_iff
#print axioms response_probability_identifiable_iff
#print axioms fixed_domain_response_ratio_identifiable_iff

end CtfLean.CompletedRatioCriterion
