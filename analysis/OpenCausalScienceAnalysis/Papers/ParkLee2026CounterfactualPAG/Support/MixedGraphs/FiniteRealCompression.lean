import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RealWeights
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.WeightedCompression
import Mathlib.Data.Fintype.OfMap

/-!
# Compression to the realized response tables of a finite real law

The old exogenous type need not be finite. Only original states in
positive-weight rows contribute. Two such states give the same compressed
state exactly when their complete response tables agree. Local coordinates
are likewise quotiented by equality of their mechanism tables, which
keeps block independence and preserves the model universe.
-/

namespace CtfLean.FiniteRealCompression

open WorldTerms KernelSemantics KernelFactorization FiniteExogenous FiniteEventSums RealWeights

universe v w w'
variable {Var : Type} {Value : Var → Type v} {graph : Graph Var}
variable {bidirected : Var → Var → Prop}

private theorem rows_agree_on_positive {State : Type w'} {left right : State → Prop}
    [DecidablePred left] [DecidablePred right] (rows : List (State × ℝ))
    (nonnegative : ∀ row ∈ rows, 0 ≤ row.2)
    (agreement : ∀ row ∈ rows, 0 < row.2 → (left row.1 ↔ right row.1)) :
    rowMass left rows = rowMass right rows := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    obtain ⟨state, weight⟩ := row
    have rest := ih (fun row mem => nonnegative row (List.mem_cons_of_mem _ mem))
      (fun row mem => agreement row (List.mem_cons_of_mem _ mem))
    simp only [rowMass, rest]
    by_cases positive : 0 < weight
    · have atState := agreement (state, weight) List.mem_cons_self positive
      by_cases occurs : left state
      · simp only [ite_eq_left occurs, ite_eq_left (atState.mp occurs)]
      · have absent : ¬ right state := fun other => occurs (atState.mpr other)
        simp only [ite_eq_right occurs, ite_eq_right absent]
    · have weightZero : weight = 0 := le_antisymm (le_of_not_gt positive)
        (nonnegative (state, weight) List.mem_cons_self)
      simp [weightZero]

/-- A weighted finite law ignores all states without a positive row. -/
theorem mass_agrees_on_positive {State : Type w'} (law : FiniteLaw State ℝ)
    (left right : State → Prop)
    (agreement : ∀ state weight, (state, weight) ∈ law.rows → 0 < weight →
      (left state ↔ right state)) :
    mass law left = mass law right := by
  unfold mass eventMass
  exact @rows_agree_on_positive State left right
    (fun state => Classical.propDecidable (left state))
    (fun state => Classical.propDecidable (right state))
    law.rows law.nonnegative (fun row mem positive => agreement row.1 row.2 mem positive)

variable (model : PositiveModel.{v, w} Value graph bidirected)

def InSupport (state : model.State) : Prop :=
  ∃ weight : ℝ, (state, weight) ∈ model.law.rows ∧ 0 < weight

abbrev Supported := Subtype (InSupport model)

private theorem supported_nonempty : Nonempty (Supported model) := by
  let probability := finiteProbability model.law
  by_contra noState
  have equal : probability.mass (fun _ => True) = probability.mass (fun _ => False) :=
    mass_agrees_on_positive model.law _ _ (fun state weight mem positive =>
      (noState ⟨⟨state, weight, mem, positive⟩⟩).elim)
  rw [probability.total, probability.empty] at equal
  exact one_ne_zero equal

private def tableSetoid : Setoid (Supported model) where
  r x y := responseState model.mechanism.toModel x.val = responseState model.mechanism.toModel y.val
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun first second => first.trans second⟩

/-- The carrier contains exactly the distinct realized positive-weight tables. -/
abbrev CompressedState := Quotient (tableSetoid model)

def classifyState (point : Supported model) : CompressedState model :=
  Quotient.mk (tableSetoid model) point

/-- Off-support input values can be sent to any supported table. The
equivalence results only use the map on positive rows. -/
noncomputable def stateImage (state : model.State) : CompressedState model := by
  classical
  exact if supported : InSupport model state then classifyState model ⟨state, supported⟩
    else classifyState model (Classical.choice (supported_nonempty model))

theorem stateImage_on_support (state : model.State) (supported : InSupport model state) :
    stateImage model state = classifyState model ⟨state, supported⟩ := by
  unfold stateImage
  exact dite_eq_left supported

/-- Two supported states give the same compressed state exactly when
their complete structural response tables agree. -/
theorem classifyState_eq_iff (first second : Supported model) :
    classifyState model first = classifyState model second ↔
      responseState model.mechanism.toModel first.val =
      responseState model.mechanism.toModel second.val :=
  ⟨Quotient.exact, @Quotient.sound (Supported model) (tableSetoid model) first second⟩

theorem all_compressed_states_realized (state : CompressedState model) :
    ∃ old weight, (old, weight) ∈ model.law.rows ∧ 0 < weight ∧ stateImage model old = state := by
  refine Quotient.inductionOn state ?_
  intro old
  obtain ⟨weight, member, positive⟩ := old.property
  exact ⟨old.val, weight, member, positive, stateImage_on_support model old.val old.property⟩

private noncomputable def supportedRows : List (Supported model) := by
  classical
  exact model.law.rows.attach.filterMap fun row =>
    if positive : 0 < row.val.2 then some ⟨row.val.1, row.val.2, row.property, positive⟩ else none

private theorem supported_rows_complete (state : Supported model) : state ∈ supportedRows model := by
  classical
  obtain ⟨weight, member, positive⟩ := state.property
  let row : {r : model.State × ℝ // r ∈ model.law.rows} := ⟨(state.val, weight), member⟩
  refine List.mem_filterMap.mpr ⟨row, List.mem_attach _ _, ?_⟩
  simp only [row, dite_eq_left positive]

private theorem compressed_state_enumerated :
    ∃ rows : List (CompressedState model), rows.Nodup ∧ ∀ state, state ∈ rows := by
  let all := (supportedRows model).map (classifyState model)
  have complete (state : CompressedState model) : state ∈ all := by
    refine Quotient.inductionOn state ?_
    intro original
    exact List.mem_map.mpr ⟨original, supported_rows_complete model original, rfl⟩
  obtain ⟨reduced, unique, same⟩ := FiniteLists.nodup_with_same_members all
  exact ⟨reduced, unique, fun state => (same state).mpr (complete state)⟩

private noncomputable def atomList : List (CompressedState model) :=
  Classical.choose (compressed_state_enumerated model)

private theorem atom_list_nodup : (atomList model).Nodup :=
  (Classical.choose_spec (compressed_state_enumerated model)).1

private theorem atom_list_complete (state : CompressedState model) : state ∈ atomList model :=
  (Classical.choose_spec (compressed_state_enumerated model)).2 state

@[instance_reducible]
noncomputable def compressedFintype : Fintype (CompressedState model) := by
  classical
  exact Fintype.ofList (atomList model) (atom_list_complete model)

private def localSetoid (x : Var) : Setoid (model.mechanism.Local x) where
  r first second := model.mechanism.mechanism x first = model.mechanism.mechanism x second
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun first second => first.trans second⟩

abbrev CompressedCoordinate (x : Var) := Quotient (localSetoid model x)

def coordinateImage (x : Var) (point : model.mechanism.Local x) : CompressedCoordinate model x :=
  Quotient.mk (localSetoid model x) point

private def localCoordinate (x : Var) (state : CompressedState model) : CompressedCoordinate model x :=
  Quotient.lift (fun old : Supported model =>
    coordinateImage model x (model.mechanism.project x old.val))
    (fun _ _ (same : (tableSetoid model).r _ _) => Quotient.sound (congrFun same x)) state

abbrev compressedMechanism : LocalModel.{0, v, w, w} Value (CompressedState model) graph where
  Local := CompressedCoordinate model
  project := localCoordinate model
  mechanism x := Quotient.lift (model.mechanism.mechanism x) (fun _ _ same => same)

theorem local_coordinate_on_support (x : Var) (state : model.State) (supported : InSupport model state) :
    (compressedMechanism model).project x (stateImage model state) =
      coordinateImage model x (model.mechanism.project x state) := by
  rw [stateImage_on_support model state supported]
  rfl

theorem response_table_on_support (state : model.State) (supported : InSupport model state) :
    responseState (compressedMechanism model).toModel (stateImage model state) =
      responseState model.mechanism.toModel state := by
  rw [stateImage_on_support model state supported]
  rfl

theorem hard_response_on_support (state : model.State) (supported : InSupport model state)
    (hard : HardIntervention Value) (x : Var) :
    runHard (compressedMechanism model).toModel (stateImage model state) hard x =
      runHard model.mechanism.toModel state hard x := by
  calc
    _ = runHard (tableModel Value graph)
        (responseState (compressedMechanism model).toModel (stateImage model state)) hard x :=
      (hard_compression (compressedMechanism model).toModel (stateImage model state) hard x).symm
    _ = _ := by
      rw [response_table_on_support model state supported]
      exact hard_compression model.mechanism.toModel state hard x

noncomputable def compressedLaw : FiniteLaw (CompressedState model) ℝ :=
  WeightedCompression.ofProbability ((finiteProbability model.law).map (stateImage model))
    (atomList model) (atom_list_nodup model) (atom_list_complete model)

theorem compressed_law_mass :
    mass (compressedLaw model) = pushforward (mass model.law) (stateImage model) :=
  WeightedCompression.ofProbability_mass ((finiteProbability model.law).map (stateImage model))
    (atomList model) (atom_list_nodup model) (atom_list_complete model)

/-- The full response-table joint law is the same, so every structural
term event can use the same table-level interpretation. -/
theorem response_table_law_eq :
    pushforward (mass (compressedLaw model)) (responseState (compressedMechanism model).toModel) =
      pushforward (mass model.law) (responseState model.mechanism.toModel) := by
  funext event
  rw [compressed_law_mass]
  apply mass_agrees_on_positive
  intro state weight included positive
  change event (responseState (compressedMechanism model).toModel (stateImage model state)) ↔
    event (responseState model.mechanism.toModel state)
  rw [response_table_on_support model state ⟨weight, included, positive⟩]

theorem compressed_term_event_eq (atoms : List (TermAtom Value graph)) :
    mass (compressedLaw model) (fun state =>
      termEventHolds (compressedMechanism model).toModel state atoms) =
    mass model.law (fun state => termEventHolds model.mechanism.toModel state atoms) := by
  rw [← term_event_mass_compression (compressedMechanism model).toModel (mass (compressedLaw model)),
    response_table_law_eq, term_event_mass_compression]

/-- The two models have the same law of complete hard responses, not just
the same marginals under separate interventions. -/
theorem all_response_events
    (event : (HardIntervention Value → Valuation Value) → Prop) :
    mass (compressedLaw model) (fun state => event (runHard (compressedMechanism model).toModel state)) =
      mass model.law (fun state => event (runHard model.mechanism.toModel state)) := by
  rw [compressed_law_mass]
  apply mass_agrees_on_positive
  intro state weight mem positive
  have same := funext (fun hard => funext (hard_response_on_support model state
    ⟨weight, mem, positive⟩ hard))
  change event (runHard (compressedMechanism model).toModel (stateImage model state)) ↔
    event (runHard model.mechanism.toModel state)
  rw [same]

theorem compressed_kernel_eq (retained : Var → Prop) (row : Valuation Value) :
    kernelMass (compressedMechanism model).toModel (compressedLaw model) retained row =
      kernelMass model.mechanism.toModel model.law retained row := by
  classical
  exact all_response_events model (fun response => ∀ x, retained x →
    response (clampOutside retained row) x = row x)

theorem compressed_observed_eq (row : Valuation Value) :
    observedMass (compressedMechanism model).toModel (compressedLaw model) row =
      observedMass model.mechanism.toModel model.law row :=
  all_response_events model (fun response => ∀ x, response (fun _ => none) x = row x)

theorem compressed_nested_event_eq {n : Nat} (plan : WorldPlan Value n)
    (atoms : List (WorldAtom Value n)) :
    mass (compressedLaw model) (fun state =>
      worldEventHolds (runWorld (runHard (compressedMechanism model).toModel state) plan) atoms) =
    mass model.law (fun state =>
      worldEventHolds (runWorld (runHard model.mechanism.toModel state) plan) atoms) :=
  all_response_events model (fun response => worldEventHolds (runWorld response plan) atoms)

private def blockImage (block : Var → Prop)
    (coordinates : (x : Subtype block) → model.mechanism.Local x.val) :
    (x : Subtype block) → CompressedCoordinate model x.val :=
  fun x => coordinateImage model x.val (coordinates x)

theorem compressed_block_agreement_on_support (block : Var → Prop)
    (state : model.State) (supported : InSupport model state) :
    (compressedMechanism model).stateBlock block (stateImage model state) =
      blockImage model block (model.mechanism.stateBlock block state) := by
  funext x
  exact local_coordinate_on_support model x.val state supported

theorem compressed_block_independence :
    TermDAGEvaluation.Compatible (compressedMechanism model) (compressedLaw model) bidirected := by
  intro left right disjoint
  have mapped := (model.independent left right disjoint).map
    (blockImage model left) (blockImage model right)
  rw [compressed_law_mass]
  intro leftEvent rightEvent
  unfold pushforward
  calc
    _ = mass model.law (fun state =>
        leftEvent (blockImage model left (model.mechanism.stateBlock left state)) ∧
        rightEvent (blockImage model right (model.mechanism.stateBlock right state))) := by
      apply mass_agrees_on_positive
      intro state weight mem positive
      change (leftEvent ((compressedMechanism model).stateBlock left (stateImage model state)) ∧
        rightEvent ((compressedMechanism model).stateBlock right (stateImage model state))) ↔ _
      rw [compressed_block_agreement_on_support model left state ⟨weight, mem, positive⟩,
        compressed_block_agreement_on_support model right state ⟨weight, mem, positive⟩]
    _ = mass model.law (fun state => leftEvent (blockImage model left
          (model.mechanism.stateBlock left state))) *
        mass model.law (fun state => rightEvent (blockImage model right
          (model.mechanism.stateBlock right state))) := mapped leftEvent rightEvent
    _ = _ := by
      congr 1
      · apply mass_agrees_on_positive
        intro state weight mem positive
        change _ ↔ leftEvent ((compressedMechanism model).stateBlock left (stateImage model state))
        rw [compressed_block_agreement_on_support model left state ⟨weight, mem, positive⟩]
      · apply mass_agrees_on_positive
        intro state weight mem positive
        change _ ↔ rightEvent ((compressedMechanism model).stateBlock right (stateImage model state))
        rw [compressed_block_agreement_on_support model right state ⟨weight, mem, positive⟩]

/-- The compressed finite carrier is another positive model in the same
class, with the same state universe. -/
noncomputable def compress : PositiveModel.{v, w} Value graph bidirected where
  State := CompressedState model
  mechanism := compressedMechanism model
  law := compressedLaw model
  independent := compressed_block_independence model
  positive row := (compressed_observed_eq model row).symm ▸ model.positive row

noncomputable instance : Fintype (compress model).State := compressedFintype model

theorem supplied_preserved {Experiment : Type} (experimentNodes : Experiment → List Var) :
    supplied experimentNodes (compress model) = supplied experimentNodes model := by
  funext experiment row
  exact compressed_kernel_eq model (fun x => x ∈ experimentNodes experiment) row

#print axioms all_compressed_states_realized
#print axioms compressedFintype
#print axioms response_table_law_eq
#print axioms compressed_term_event_eq
#print axioms all_response_events
#print axioms compressed_nested_event_eq
#print axioms compressed_block_independence
#print axioms supplied_preserved

end CtfLean.FiniteRealCompression
