import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RationalWitnessWeights

/-! Rationality of the actual finite support and primitive marginals
after parent recording. -/

namespace CtfLean.RationalWitnessWeights

open WorldTerms FiniteExogenous FiniteProductLaw KernelSemantics KernelFactorization
open CliqueRootRecording ParentRecording

theorem product_rationalRows {A B : Type*} (left : FiniteLaw A ℝ) (right : FiniteLaw B ℝ)
    (leftRational : RationalRows left) (rightRational : RationalRows right) :
    RationalRows (RelabelProductLaw.product left right) := by
  intro entry present
  change entry ∈ left.rows.flatMap (fun (x, w) => right.rows.map (fun (y, v) => ((x, y), w * v))) at present
  obtain ⟨⟨x, w⟩, listedLeft, listed⟩ := List.mem_flatMap.mp present
  obtain ⟨⟨y, v⟩, listedRight, rfl⟩ := List.mem_map.mp listed
  exact (leftRational (x, w) listedLeft).mul (rightRational (y, v) listedRight)

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value Recorded : V → Type} {graph : Graph V} {bidirected : V → V → Prop}
variable [∀ x, Fintype (ParentValues Recorded graph x)]
variable (shape : ∀ x, Recorded x ≃ Value x × ParentValues Recorded graph x)

theorem resetPositiveModel_rationalRows (reference : Valuation Recorded) (q : ℚ)
    (low : 0 < (q : ℝ)) (high : (q : ℝ) ≤ 1) (original : PositiveModel Value graph bidirected)
    (rational : RationalRows original.law) :
    RationalRows (resetPositiveModel shape reference (q : ℝ) low high original).law :=
  product_rationalRows original.law (resetLaw reference (q : ℝ) low.le high)
    rational (resetLaw_rationalRows reference q low.le high)

omit [Fintype V] [DecidableEq V] in
theorem presentation_rationalMass {D : V → Type} {model : PositiveModel D graph bidirected}
    (roots : Presentation model) (rational : ∀ r a, IsRational (roots.weight r a)) :
    RationalMass model.law := by
  intro event
  rw [roots.mass_eq]
  unfold rootMass
  let _ := roots.rootFinite
  let _ := roots.rootDecidableEq
  let _ := roots.rootValueFinite
  exact finiteMass_isRational _ (productWeight_isRational _ rational) (event ∘ roots.encode)

theorem withReset_rational_weights (reference : Valuation Recorded) (q : ℚ)
    (low : 0 < (q : ℝ)) (high : (q : ℝ) ≤ 1) {original : PositiveModel Value graph bidirected}
    (roots : Presentation original) (rational : ∀ r a, IsRational (roots.weight r a)) :
    ∀ r a, IsRational ((roots.withReset shape reference (q : ℝ) low high).weight r a) := by
  rintro (root | x) a
  · exact rational root a
  · exact resetWeight_isRational q x a

/-- Apply the rational search rate to the actual positive recording models.
The state weights are rational given rational original finite support weights. -/
theorem rational_recorded_response_counterpair {Experiment : Type}
    (nodes : Experiment → List V) (reference : Valuation Recorded)
    (left right : PositiveModel Value graph bidirected)
    (leftRational : RationalRows left.law) (rightRational : RationalRows right.law)
    (event : ResponseState Recorded graph → Prop)
    (agreement : RealWeights.supplied nodes left = RealWeights.supplied nodes right)
    (different : mass left.law (fun state => event
        (responseState (recordedModel shape left.mechanism.toModel) state)) ≠
      mass right.law (fun state => event
        (responseState (recordedModel shape right.mechanism.toModel) state))) :
    ∃ step : ℕ,
      let first := resetPositiveModel shape reference (searchRate step : ℝ)
        (searchRate_pos step) (searchRate_le_one step) left
      let second := resetPositiveModel shape reference (searchRate step : ℝ)
        (searchRate_pos step) (searchRate_le_one step) right
      RationalRows first.law ∧ RationalRows second.law ∧
      RealWeights.supplied nodes first = RealWeights.supplied nodes second ∧
      mass first.law (fun state => event (responseState first.mechanism.toModel state)) ≠
        mass second.law (fun state => event (responseState second.mechanism.toModel state)) := by
  let firstEvent (state : left.State × ResetNoise Recorded graph) :=
    event (responseState (resetModel shape left.mechanism.toModel) state)
  let secondEvent (state : right.State × ResetNoise Recorded graph) :=
    event (responseState (resetModel shape right.mechanism.toModel) state)
  have atZero : mass left.law (fun state => firstEvent (state, fun _ => none)) ≠
      mass right.law (fun state => secondEvent (state, fun _ => none)) := by
    simpa only [firstEvent, secondEvent, noReset_responseState] using different
  obtain ⟨step, preserves⟩ := recorded_searchRate_eventually_contrast reference left.law right.law
    firstEvent secondEvent atZero
  exact ⟨step, resetPositiveModel_rationalRows shape reference _ _ _ left leftRational,
    resetPositiveModel_rationalRows shape reference _ _ _ right rightRational,
    resetPositiveModels_supplied_agree shape nodes reference _ _ _ left right agreement,
    preserves step le_rfl⟩

#print axioms rational_recorded_response_counterpair
#print axioms withReset_rational_weights

end CtfLean.RationalWitnessWeights
