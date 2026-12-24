import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ParentRecordingReset
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TermRatioSemantics
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteRealCompression
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-! A common small positive reset rate preserves any deterministic recording
contrast and provides an actual positive graph-compatible counterpair. -/

namespace CtfLean.ParentRecording

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open FiniteProductLaw RelabelProductLaw TermRatioSemantics
open scoped BigOperators

universe s t
variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value Recorded : V → Type} {graph : Graph V} {State : Type s} {OtherState : Type t}
variable [∀ x, Fintype (ParentValues Recorded graph x)]
variable (shape : ∀ x, Recorded x ≃ Value x × ParentValues Recorded graph x)

noncomputable def resetMixMass (law : FiniteLaw State ℝ)
    (event : State × ResetNoise Recorded graph → Prop) (epsilon : ℝ) : ℝ :=
  ∑ noise, mass law (fun state => event (state, noise)) * productWeight (resetWeight epsilon) noise

theorem mass_product_resetLaw (law : FiniteLaw State ℝ)
    (event : State × ResetNoise Recorded graph → Prop)
    (reference : Valuation Recorded) (epsilon : ℝ) (low : 0 ≤ epsilon) (high : epsilon ≤ 1) :
    mass (product law (resetLaw reference epsilon low high)) event = resetMixMass law event epsilon := by
  classical
  have decomposed := mass_image law (resetLaw reference epsilon low high) id
    (fun state noise => event (state, noise))
  change mass (product law (resetLaw reference epsilon low high)) event =
    ∑ noise, mass law (fun state => event (state, noise)) *
      mass (resetLaw reference epsilon low high) (fun other => other = noise) at decomposed
  rw [decomposed]
  unfold resetMixMass
  apply Finset.sum_congr rfl
  intro noise _
  rw [resetLaw, ofProduct_mass]
  apply congrArg (fun weight => mass law (fun state => event (state, noise)) * weight)
  unfold finiteMass
  rw [Finset.sum_eq_single noise]
  · exact ite_eq_left rfl
  · intro other _ different
    exact ite_eq_right different
  · exact fun absent => (absent (Finset.mem_univ _)).elim

/-- On the admissible rates this continuous function is the actual event
mass. Its finite formula also defines it on all real arguments. -/
theorem resetMixMass_continuous (law : FiniteLaw State ℝ)
    (event : State × ResetNoise Recorded graph → Prop) :
    Continuous (resetMixMass law event) := by
  classical
  unfold resetMixMass productWeight
  apply continuous_finsetSum _
  intro noise _
  apply continuous_const.mul
  apply continuous_finsetProd _
  intro x _
  cases noise x <;> simp only [resetWeight] <;> fun_prop

theorem resetMixMass_zero (law : FiniteLaw State ℝ)
    (event : State × ResetNoise Recorded graph → Prop) :
    resetMixMass law event 0 = mass law (fun state => event (state, fun _ => none)) := by
  classical
  let original : ResetNoise Recorded graph := fun _ => none
  unfold resetMixMass
  rw [Finset.sum_eq_single original]
  · have normalized : productWeight (resetWeight 0) original = 1 := by
      apply Finset.prod_eq_one
      intro x _
      simp [original, resetWeight]
    rw [normalized, mul_one]
  · intro other _ different
    have mismatch : ∃ x, other x ≠ none := by
      by_contra all
      apply different
      funext x
      exact Classical.byContradiction fun wrong => all ⟨x, wrong⟩
    obtain ⟨x, mismatch⟩ := mismatch
    have zero : productWeight (resetWeight 0) other = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ x)
      cases value : other x with
      | none => exact (mismatch value).elim
      | some tuple => simp [resetWeight]
    rw [zero, mul_zero]
  · exact fun absent => (absent (Finset.mem_univ _)).elim

theorem exists_positive_reset_rate_of_contrast (reference : Valuation Recorded)
    (left : FiniteLaw State ℝ) (right : FiniteLaw OtherState ℝ)
    (firstEvent : State × ResetNoise Recorded graph → Prop)
    (secondEvent : OtherState × ResetNoise Recorded graph → Prop)
    (different : mass left (fun state => firstEvent (state, fun _ => none)) ≠
      mass right (fun state => secondEvent (state, fun _ => none))) :
    ∃ (epsilon : ℝ) (low : 0 < epsilon) (high : epsilon ≤ 1),
      mass (product left (resetLaw reference epsilon low.le high)) firstEvent ≠
        mass (product right (resetLaw reference epsilon low.le high)) secondEvent := by
  have hOpen : IsOpen {epsilon | resetMixMass left firstEvent epsilon ≠
      resetMixMass right secondEvent epsilon} :=
    isOpen_ne_fun (resetMixMass_continuous left firstEvent) (resetMixMass_continuous right secondEvent)
  have atZero : (0 : ℝ) ∈ {epsilon | resetMixMass left firstEvent epsilon ≠
      resetMixMass right secondEvent epsilon} := by
    change resetMixMass left firstEvent 0 ≠ resetMixMass right secondEvent 0
    rw [resetMixMass_zero, resetMixMass_zero]
    exact different
  obtain ⟨delta, positive, neighborhood⟩ := Metric.isOpen_iff.mp hOpen 0 atZero
  let epsilon := min (delta / 2) (1 / 2)
  have lower : 0 < epsilon := lt_min (half_pos positive) (by norm_num)
  have upper : epsilon ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have inBall : epsilon ∈ Metric.ball (0 : ℝ) delta := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos lower]
    exact (min_le_left _ _).trans_lt (half_lt_self positive)
  refine ⟨epsilon, lower, upper, ?_⟩
  rw [mass_product_resetLaw, mass_product_resetLaw]
  exact neighborhood inBall

variable {bidirected : V → V → Prop}

noncomputable def resetPositiveModel
    (reference : Valuation Recorded) (epsilon : ℝ) (low : 0 < epsilon) (high : epsilon ≤ 1)
    (original : RealWeights.PositiveModel.{0,0} Value graph bidirected) :
    RealWeights.PositiveModel.{0,0} Recorded graph bidirected where
  State := original.State × ResetNoise Recorded graph
  mechanism := resetLocalModel shape original.mechanism
  law := product original.law (resetLaw reference epsilon low.le high)
  independent := reset_compatible shape reference epsilon low.le high original.mechanism original.law
    bidirected original.independent
  positive row := reset_observed_positive shape reference epsilon low high original.mechanism.toModel
    original.law original.positive row

theorem resetPositiveModels_supplied_agree {Experiment : Type} (nodes : Experiment → List V)
    (reference : Valuation Recorded) (epsilon : ℝ) (low : 0 < epsilon) (high : epsilon ≤ 1)
    (left right : RealWeights.PositiveModel.{0,0} Value graph bidirected)
    (agreement : RealWeights.supplied nodes left = RealWeights.supplied nodes right) :
    RealWeights.supplied nodes (resetPositiveModel shape reference epsilon low high left) =
      RealWeights.supplied nodes (resetPositiveModel shape reference epsilon low high right) := by
  funext experiment row
  exact reset_supplied_agreement shape reference epsilon low.le high nodes
    left.mechanism.toModel right.mechanism.toModel left.law right.law
    (fun q assignment => congrFun (congrFun agreement q) assignment) experiment row

theorem positive_response_counterpair_of_deterministic_contrast {Experiment : Type}
    (nodes : Experiment → List V) (reference : Valuation Recorded)
    (left right : RealWeights.PositiveModel.{0,0} Value graph bidirected)
    (event : ResponseState Recorded graph → Prop)
    (same : RealWeights.supplied nodes left = RealWeights.supplied nodes right)
    (different : mass left.law (fun state => event (responseState (recordedModel shape left.mechanism.toModel) state)) ≠
      mass right.law (fun state => event (responseState (recordedModel shape right.mechanism.toModel) state))) :
    ∃ first second : RealWeights.PositiveModel.{0,0} Recorded graph bidirected,
      RealWeights.supplied nodes first = RealWeights.supplied nodes second ∧
      mass first.law (fun state => event (responseState first.mechanism.toModel state)) ≠
        mass second.law (fun state => event (responseState second.mechanism.toModel state)) := by
  let firstEvent (state : left.State × ResetNoise Recorded graph) :=
    event (responseState (resetModel shape left.mechanism.toModel) state)
  let secondEvent (state : right.State × ResetNoise Recorded graph) :=
    event (responseState (resetModel shape right.mechanism.toModel) state)
  have initialContrast : mass left.law (fun state => firstEvent (state, fun _ => none)) ≠
      mass right.law (fun state => secondEvent (state, fun _ => none)) := by
    simpa only [firstEvent, secondEvent, noReset_responseState] using different
  obtain ⟨epsilon, low, high, contrast⟩ :=
    exists_positive_reset_rate_of_contrast reference left.law right.law firstEvent secondEvent initialContrast
  exact ⟨resetPositiveModel shape reference epsilon low high left,
    resetPositiveModel shape reference epsilon low high right,
    resetPositiveModels_supplied_agree shape nodes reference epsilon low high left right same, contrast⟩

/-- The exact deterministic contrast for the interpreted query suffices for
two positive models on the enlarged domain with the same supplied kernels. -/
theorem positive_term_counterpair_of_deterministic_contrast {Experiment : Type}
    (nodes : Experiment → List V) (reference : Valuation Recorded)
    (left right : RealWeights.PositiveModel.{0,0} Value graph bidirected)
    (atoms : List (TermAtom Recorded graph))
    (same : RealWeights.supplied nodes left = RealWeights.supplied nodes right)
    (different : mass left.law (fun state => termEventHolds (recordedModel shape left.mechanism.toModel) state atoms) ≠
      mass right.law (fun state => termEventHolds (recordedModel shape right.mechanism.toModel) state atoms)) :
    ∃ first second : RealWeights.PositiveModel.{0,0} Recorded graph bidirected,
      RealWeights.supplied nodes first = RealWeights.supplied nodes second ∧
      termProbability first atoms ≠ termProbability second atoms := by
  have tableContrast : mass left.law
      (fun state => tableEvent atoms (responseState (recordedModel shape left.mechanism.toModel) state)) ≠
    mass right.law
      (fun state => tableEvent atoms (responseState (recordedModel shape right.mechanism.toModel) state)) := by
    change pushforward (mass left.law) (responseState (recordedModel shape left.mechanism.toModel))
        (tableEvent atoms) ≠
      pushforward (mass right.law) (responseState (recordedModel shape right.mechanism.toModel))
        (tableEvent atoms)
    rw [show tableEvent atoms = (fun tables => termEventHolds (tableModel Recorded graph) tables atoms) from rfl,
      term_event_mass_compression, term_event_mass_compression]
    exact different
  obtain ⟨first, second, agreement, contrast⟩ :=
    positive_response_counterpair_of_deterministic_contrast shape nodes reference left right (tableEvent atoms)
      same tableContrast
  refine ⟨first, second, agreement, ?_⟩
  rw [termProbability_eq_table_event_mass, termProbability_eq_table_event_mass]
  exact contrast

/-- The witnesses can be chosen with genuinely finite exogenous carriers.
Compression only needs a finite weighted law, so it also covers old models
whose state type is larger than their finite support. -/
theorem finite_positive_term_counterpair_of_deterministic_contrast {Experiment : Type}
    (nodes : Experiment → List V) (reference : Valuation Recorded)
    (left right : RealWeights.PositiveModel.{0,0} Value graph bidirected)
    (atoms : List (TermAtom Recorded graph))
    (same : RealWeights.supplied nodes left = RealWeights.supplied nodes right)
    (different : mass left.law (fun state => termEventHolds (recordedModel shape left.mechanism.toModel) state atoms) ≠
      mass right.law (fun state => termEventHolds (recordedModel shape right.mechanism.toModel) state atoms)) :
    ∃ first second : RealWeights.PositiveModel.{0,0} Recorded graph bidirected,
      Nonempty (Fintype first.State) ∧ Nonempty (Fintype second.State) ∧
      RealWeights.supplied nodes first = RealWeights.supplied nodes second ∧
      termProbability first atoms ≠ termProbability second atoms := by
  obtain ⟨first, second, agreement, contrast⟩ :=
    positive_term_counterpair_of_deterministic_contrast shape nodes reference left right atoms same different
  refine ⟨FiniteRealCompression.compress first, FiniteRealCompression.compress second,
    ⟨inferInstance⟩, ⟨inferInstance⟩, ?_, ?_⟩
  · exact (FiniteRealCompression.supplied_preserved first nodes).trans
      (agreement.trans (FiniteRealCompression.supplied_preserved second nodes).symm)
  · have preserves (model : RealWeights.PositiveModel.{0,0} Recorded graph bidirected) :
        termProbability (FiniteRealCompression.compress model) atoms = termProbability model atoms :=
      FiniteRealCompression.compressed_term_event_eq model atoms
    rw [preserves, preserves]
    exact contrast

#print axioms mass_product_resetLaw
#print axioms resetMixMass_zero
#print axioms exists_positive_reset_rate_of_contrast
#print axioms positive_term_counterpair_of_deterministic_contrast
#print axioms finite_positive_term_counterpair_of_deterministic_contrast

end CtfLean.ParentRecording
