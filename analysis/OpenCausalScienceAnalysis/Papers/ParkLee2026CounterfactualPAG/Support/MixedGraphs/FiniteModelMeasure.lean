import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.MeasurableSCMCompression

/-! Interpret a finite real-weight SCM as an ordinary probability measure. -/

namespace CtfLean.MeasurableSCMCompression

open MeasureTheory ProbabilityTheory
open WorldTerms FiniteExogenous KernelSemantics KernelFactorization FiniteEventSums

variable {State : Type*}

private noncomputable def rowMeasure [MeasurableSpace State] : List (State × ℝ) → Measure State
  | [] => 0
  | (state, weight) :: rest => ENNReal.ofReal weight • Measure.dirac state + rowMeasure rest

private theorem rowMass_nonnegative (event : State → Prop) [DecidablePred event]
    (rows : List (State × ℝ)) (nonnegative : ∀ entry ∈ rows, 0 ≤ entry.2) :
    0 ≤ rowMass event rows := by
  induction rows with
  | nil => exact le_rfl
  | cons row tail ih =>
    obtain ⟨state, weight⟩ := row
    have weightNonnegative := nonnegative (state, weight) List.mem_cons_self
    have tailNonnegative := ih (fun _ mem => nonnegative _ (List.mem_cons_of_mem _ mem))
    simp only [rowMass]
    exact add_nonneg (ite_nonneg weightNonnegative le_rfl) tailNonnegative

private theorem rowMeasure_apply [MeasurableSpace State] [DiscreteMeasurableSpace State]
    (rows : List (State × ℝ)) (nonnegative : ∀ entry ∈ rows, 0 ≤ entry.2) (event : Set State) :
    rowMeasure rows event = (by classical exact ENNReal.ofReal (rowMass (fun state => state ∈ event) rows)) := by
  classical
  induction rows with
  | nil => simp [rowMeasure, rowMass]
  | cons row tail ih =>
    obtain ⟨state, weight⟩ := row
    have positive := nonnegative (state, weight) List.mem_cons_self
    have tailWeights : ∀ entry ∈ tail, 0 ≤ entry.2 :=
      fun _ mem => nonnegative _ (List.mem_cons_of_mem _ mem)
    have tailPositive := rowMass_nonnegative (fun point => point ∈ event) tail tailWeights
    rw [rowMeasure, add_apply, smul_apply,
      Measure.dirac_apply' state MeasurableSet.of_discrete, ih tailWeights, rowMass,
      ENNReal.ofReal_add (ite_nonneg positive le_rfl) tailPositive]
    by_cases inside : state ∈ event
    · simp [inside]
    · simp [inside]

noncomputable def measureOfLaw [MeasurableSpace State] (law : FiniteLaw State ℝ) : Measure State :=
  rowMeasure law.rows

theorem measureOfLaw_apply [MeasurableSpace State] [DiscreteMeasurableSpace State]
    (law : FiniteLaw State ℝ) (event : Set State) :
    measureOfLaw law event = ENNReal.ofReal (mass law (fun state => state ∈ event)) :=
  rowMeasure_apply law.rows law.nonnegative event

theorem measureOfLaw_total [MeasurableSpace State] [DiscreteMeasurableSpace State]
    (law : FiniteLaw State ℝ) : IsProbabilityMeasure (measureOfLaw law) := by
  constructor
  rw [measureOfLaw_apply]
  change ENNReal.ofReal (mass law (fun _ => True)) = 1
  have total : mass law (fun _ => True) = 1 := (finiteProbability law).total
  rw [total, ENNReal.ofReal_one]

theorem measureOfLaw_mass [MeasurableSpace State] [DiscreteMeasurableSpace State]
    (law : FiniteLaw State ℝ) :
    MeasurableCompression.realMass (measureOfLaw law) = mass law := by
  funext event
  unfold MeasurableCompression.realMass Measure.real
  rw [measureOfLaw_apply]
  exact ENNReal.toReal_ofReal ((finiteProbability law).nonnegative event)

private theorem indepFun_measureOfLaw [MeasurableSpace State] [DiscreteMeasurableSpace State]
    (law : FiniteLaw State ℝ) {Left Right : Type*} [MeasurableSpace Left] [MeasurableSpace Right]
    (left : State → Left) (right : State → Right)
    (independent : Independent (mass law) left right) :
    IndepFun left right (measureOfLaw law) := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro leftSet rightSet _ _
  rw [measureOfLaw_apply, measureOfLaw_apply, measureOfLaw_apply]
  have factor := independent (fun point => point ∈ leftSet) (fun point => point ∈ rightSet)
  change ENNReal.ofReal (mass law (fun state => left state ∈ leftSet ∧ right state ∈ rightSet)) =
    ENNReal.ofReal (mass law (fun state => left state ∈ leftSet)) *
      ENNReal.ofReal (mass law (fun state => right state ∈ rightSet))
  rw [factor]
  exact ENNReal.ofReal_mul ((finiteProbability law).nonnegative (fun state => left state ∈ leftSet))

universe v w
variable {Var : Type} {Value : Var → Type v} {graph : Graph Var}
variable {bidirected : Var → Var → Prop}

noncomputable def ofFiniteSCM (model : RealWeights.PositiveModel.{v, w} Value graph bidirected) :
    SCM.{v, w} Value graph bidirected where
  State := model.State
  stateSpace := ⊤
  mechanism := model.mechanism
  localSpace _ := ⊤
  law := @measureOfLaw model.State ⊤ model.law
  total := @measureOfLaw_total model.State ⊤ inferInstance model.law
  projectMeasurable _ := @Measurable.of_discrete _ _ ⊤ ⊤ inferInstance _
  tableMeasurable _ := @Measurable.of_discrete _ _ ⊤ ⊤ inferInstance _
  independent := by
    dsimp only
    intro left right separated
    let : MeasurableSpace model.State := ⊤
    let : ∀ x, MeasurableSpace (model.mechanism.Local x) := fun _ => ⊤
    exact indepFun_measureOfLaw model.law _ _ (model.independent left right separated)

theorem ofFiniteSCM_eventMass (model : RealWeights.PositiveModel.{v, w} Value graph bidirected) :
    (ofFiniteSCM model).eventMass = mass model.law :=
  @measureOfLaw_mass model.State ⊤ inferInstance model.law

noncomputable def ofFinite (model : RealWeights.PositiveModel.{v, w} Value graph bidirected) :
    PositiveSCM.{v, w} Value graph bidirected :=
  ⟨ofFiniteSCM model, fun row => by
    unfold SCM.observed SCM.hardMass
    rw [ofFiniteSCM_eventMass]
    exact model.positive row⟩

noncomputable def finiteResponseLaw (model : RealWeights.PositiveModel.{v, w} Value graph bidirected) :
    EventMass (ResponseState Value graph) ℝ :=
  pushforward (mass model.law) (responseState model.mechanism.toModel)

theorem ofFinite_responseLaw (model : RealWeights.PositiveModel.{v, w} Value graph bidirected) :
    (ofFinite model).val.responseLaw = finiteResponseLaw model := by
  unfold SCM.responseLaw finiteResponseLaw
  rw [show (ofFinite model).val.eventMass = mass model.law from ofFiniteSCM_eventMass model]
  rfl

theorem ofFinite_supplied {Experiment : Type} (model : RealWeights.PositiveModel.{v, w} Value graph bidirected)
    (experiments : Experiment → List Var) :
    (ofFinite model).val.supplied experiments = RealWeights.supplied experiments model := by
  classical
  funext experiment row
  unfold SCM.supplied SCM.kernel SCM.hardMass
  rw [show (ofFinite model).val.eventMass = mass model.law from ofFiniteSCM_eventMass model]
  rfl

#print axioms measureOfLaw_mass
#print axioms ofFinite_responseLaw
#print axioms ofFinite_supplied

end CtfLean.MeasurableSCMCompression
