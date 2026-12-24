import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RationalSelectedRow
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SelectedShiftedMoment
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ControlledRowAgreement
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InconsistentComponentGuards

/-! A perturbation that vanishes at ordinary full rows can change the
joint event made from separately selected mechanism rows. -/

namespace CtfLean.InvisibleBlockCounterpair

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open CompleteMomentLabels ControlledCumulantMap ControlledTau
open CombinatorialCumulants EvidenceCumulants EvidenceMixedMoments FiniteObservableMoments
open PerNodeRowMoments SelectedShiftedMoment RankedBlockCumulants SingleBlockMoment
open SourceCoordinates ControlledRowAgreement
open scoped BigOperators
open Classical

variable {V : Type} [Fintype V] [DecidableEq V] {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]
variable {bidirected : V → V → Prop} {Experiment : Type}

private abbrev RealSCM (values : V → Type) (g : Graph V) (bi : V → V → Prop) :=
  RealWeights.PositiveModel.{0, 0} values g bi

local notation "SCM" => RealSCM Value graph bidirected
local notation "Theta(" ref ")" => Label (Connected bidirected) (Basis (graph := graph) ref) → ℝ

noncomputable def selectedMass (profiles : V → Valuation Value) (active : Finset V) (m : SCM) : ℝ :=
  mass m.law (fun state => ∀ v : ↥active,
    m.mechanism.toModel.mechanism v.val state (fun p _ => profiles v.val p) = profiles v.val v.val)

omit [Fintype V] [∀ v, Fintype (Value v)]
  [∀ v, Fintype (ResponseTable Value graph v)]
  [∀ v, DecidableEq (ResponseTable Value graph v)] in
private theorem shift_zero (reference : ReferenceValues Value)
    (changed : Block (Connected bidirected)) (profiles : V → Valuation Value)
    (errors : Valuation Value) :
    shift (graph := graph) reference.reference changed profiles errors 0 =
      (0 : Theta(reference.reference)) := by
  funext label
  rcases label with ⟨block, i⟩
  by_cases same : block = changed
  · subst block
    simp [shift, SelectedRowPerturbation.rankOne]
  · simp [shift, putBlock_away _ _ _ same]

omit [Fintype V] [∀ v, Fintype (Value v)]
  [∀ v, Fintype (ResponseTable Value graph v)]
  [∀ v, DecidableEq (ResponseTable Value graph v)] in
private theorem shift_continuous (reference : ReferenceValues Value)
    (changed : Block (Connected bidirected)) (profiles : V → Valuation Value)
    (errors : Valuation Value) :
    Continuous (shift (graph := graph) reference.reference changed profiles errors) := by
  apply continuous_pi
  rintro ⟨block, i⟩
  by_cases same : block = changed
  · subst block
    simp only [shift, putBlock_at, SelectedRowPerturbation.rankOne]
    exact continuous_id.mul continuous_const
  · simp only [shift, putBlock_away _ _ _ same]
    exact continuous_const

omit [∀ v, DecidableEq (ResponseTable Value graph v)] in
private theorem invisible_block_contractions (reference : ReferenceValues Value)
    (changed : Block (Connected bidirected)) (profiles : V → Valuation Value)
    (errors : Valuation Value) (size : ℝ)
    (invisible : ∀ row : Valuation Value, (∏ v : ↥changed.val,
      (if rowAt (graph := graph) row v.val = rowAt (graph := graph) (profiles v.val) v.val then
        indicator (row v.val) (profiles v.val v.val) - indicator (row v.val) (errors v.val) else 0 : ℝ)) = 0)
    (block : Block (Connected bidirected)) (row : Valuation Value) :
      blockMap (K := ℝ) (graph := graph) reference.reference block.val (fun _ => (0 : ℝ)) row =
        blockMap (K := ℝ) (graph := graph) reference.reference block.val
          (fun i => shift (graph := graph) reference.reference changed profiles errors size ⟨block, i⟩) row := by
  classical
  by_cases same : block = changed
  · subst block
    let incoming := fun v : ↥changed.val => rowAt (graph := graph) (profiles v.val) v.val
    let plus := fun v : ↥changed.val => profiles v.val v.val
    let minus := fun v : ↥changed.val => errors v.val
    have atBlock : (fun i => shift (graph := graph) reference.reference changed profiles errors size ⟨changed, i⟩) =
        SelectedRowPerturbation.rankOne reference.reference changed.val incoming plus minus size := by
      funext i
      exact putBlock_at _ _ _ _
    rw [atBlock, blockMap_rankOne, SelectedRowPerturbation.contract_eq_guards]
    simp only [incoming, plus, minus, invisible row, mul_zero, blockMap, zero_mul, Finset.sum_const_zero]
  · have atBlock : (fun i => shift (graph := graph) reference.reference changed profiles errors size ⟨block, i⟩) = fun _ => 0 := by
      funext i
      exact putBlock_away _ _ _ same _ _
    rw [atBlock]

private noncomputable abbrev SCMCentered (reference : ReferenceValues Value) (m : SCM) [Fintype m.State] :=
  centeredMoment bidirected m (fun v => UniformCenteredBasis.primal
    (fun _ : ParentValues Value graph v => reference.reference v))

private theorem centered_eq_atom (reference : ReferenceValues Value) (m : SCM) [Fintype m.State] :
    SCMCentered reference m = atomMoment m.law (centeredObservable reference.reference m.mechanism.toModel) := by
  funext block index
  unfold SCMCentered centeredMoment atomMoment
  apply Finset.sum_congr rfl
  intro state _
  apply congrArg (fun result => mass m.law (fun other => other = state) * result)
  apply Finset.prod_congr rfl
  intro v _
  unfold centeredObservable UniformCenteredBasis.primal
  by_cases equalTable : responseState m.mechanism.toModel state v.val = (index v).val
  · simp only [UniformCenteredBasis.indicator, ite_eq_left equalTable]
  · simp only [UniformCenteredBasis.indicator, ite_eq_right equalTable]

set_option maxHeartbeats 350000 in
private theorem selected_mass_strict (reference : ReferenceValues Value)
    (changed : Block (Connected bidirected)) (active : Finset V)
    (within : changed.val ⊆ active) (nonsingleton : 1 < changed.val.card)
    (profiles : V → Valuation Value) (errors : Valuation Value)
    (errorNotOutput : ∀ v ∈ changed.val, errors v ≠ profiles v v)
    (size : ℝ) (positiveSize : 0 < size)
    (first second : SCM) [Fintype first.State] [Fintype second.State]
    (firstMoments : HasCumulants (SCMCentered reference first)
      (zeroExtend (0 : Theta(reference.reference))))
    (secondMoments : HasCumulants (SCMCentered reference second)
      (zeroExtend (shift (graph := graph) reference.reference changed profiles errors size))) :
    selectedMass profiles active first < selectedMass profiles active second := by
  classical
  let mean (v : V) := 1 / (Fintype.card (Value v) : ℝ)
  have positiveMean (v : V) : 0 < mean v := by
    unfold mean
    exact one_div_pos.mpr (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨reference.reference v⟩)
  have zeroShift : shifted mean changed.val 0 = baseline mean := by
    funext block requested
    unfold shifted
    split <;> simp
  have leftBaseline : PartitionContraction.contract
      (AffinePartitionMoments.withConstant (zeroExtend (0 : Theta(reference.reference))))
      (coefficients (graph := graph) reference.reference profiles) = baseline mean := by
    have formula := contract_selected_eq_shifted (graph := graph) reference.reference changed profiles errors errorNotOutput 0
    rw [show shift (graph := graph) reference.reference changed profiles errors 0 = 0 from shift_zero reference changed profiles errors] at formula
    exact formula.trans zeroShift
  have rightShift : PartitionContraction.contract (AffinePartitionMoments.withConstant (zeroExtend (shift (graph := graph) reference.reference changed profiles errors size)))
      (coefficients (graph := graph) reference.reference profiles) = shifted mean changed.val size :=
    contract_selected_eq_shifted (graph := graph) reference.reference changed profiles errors errorNotOutput size
  let firstFamily : Family (Basis (graph := graph) reference.reference) ℝ :=
    zeroExtend (0 : Theta(reference.reference))
  let secondFamily : Family (Basis (graph := graph) reference.reference) ℝ :=
    zeroExtend (shift (graph := graph) reference.reference changed profiles errors size)
  have fitsFirst : HasCumulants (atomMoment first.law
      (centeredObservable reference.reference first.mechanism.toModel)) firstFamily := by
    rw [← centered_eq_atom reference first]
    exact firstMoments
  have fitsSecond : HasCumulants (atomMoment second.law
      (centeredObservable reference.reference second.mechanism.toModel)) secondFamily := by
    rw [← centered_eq_atom reference second]
    exact secondMoments
  let evaluate (family : Family (fun _ : V => Unit) ℝ) :=
    partitionMoment family active (fun _ => ())
  have atFirst : selectedMass profiles active first = evaluate (baseline mean) := by
    have rows := selected_rows_eq_affine_partition (graph := graph) reference.reference
      first.mechanism.toModel first.law profiles active firstFamily fitsFirst
    change selectedMass profiles active first =
      evaluate (PartitionContraction.contract (AffinePartitionMoments.withConstant firstFamily)
        (coefficients (graph := graph) reference.reference profiles)) at rows
    exact rows.trans (congrArg evaluate leftBaseline)
  have atSecond : selectedMass profiles active second = evaluate (shifted mean changed.val size) := by
    have rows := selected_rows_eq_affine_partition (graph := graph) reference.reference
      second.mechanism.toModel second.law profiles active secondFamily fitsSecond
    change selectedMass profiles active second =
      evaluate (PartitionContraction.contract (AffinePartitionMoments.withConstant secondFamily)
        (coefficients (graph := graph) reference.reference profiles)) at rows
    exact rows.trans (congrArg evaluate rightShift)
  calc
    selectedMass profiles active first = partitionMoment (baseline mean) active (fun _ => ()) := atFirst
    _ < partitionMoment (shifted mean changed.val size) active (fun _ => ()) :=
      partition_moment_strict mean positiveMean within nonsingleton positiveSize
    _ = selectedMass profiles active second := atSecond.symm

theorem positive_counterpair_of_invisible_block
    (experimentNodes : Experiment → List V) (vertices : Enumerated V)
    (reference : ReferenceValues Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (atLeastTwo : ∀ v, 1 < Fintype.card (Value v))
    (changed : Block (Connected bidirected)) (active : Finset V)
    (within : changed.val ⊆ active) (nonsingleton : 1 < changed.val.card)
    (profiles : V → Valuation Value) (errors : Valuation Value)
    (errorNotOutput : ∀ v ∈ changed.val, errors v ≠ profiles v v)
    (invisible : ∀ row : Valuation Value, (∏ v : ↥changed.val,
      (if rowAt (graph := graph) row v.val = rowAt (graph := graph) (profiles v.val) v.val then
        indicator (row v.val) (profiles v.val v.val) - indicator (row v.val) (errors v.val) else 0 : ℝ)) = 0) :
    ∃ first second : SCM, RealWeights.supplied experimentNodes first = RealWeights.supplied experimentNodes second ∧
      selectedMass profiles active first < selectedMass profiles active second := by
  classical
  let base := fun (v : V) (_ : ParentValues Value graph v) => reference.reference v
  let _ : ∀ v, Nonempty (Value v) := fun v => ⟨reference.reference v⟩
  obtain ⟨region, openRegion, zeroIn, realizes⟩ :=
    open_uniform_cumulants (graph := graph) bidirected symmetric atLeastTwo base
  let curve := shift (graph := graph) reference.reference changed profiles errors
  have startsAtZero : curve 0 = 0 := shift_zero reference changed profiles errors
  have continuousCurve : Continuous curve := shift_continuous reference changed profiles errors
  let rates := curve ⁻¹' region
  have aroundZero : IsOpen rates := openRegion.preimage continuousCurve
  have includesZero : (0 : ℝ) ∈ rates := by simpa only [rates, Set.mem_preimage, startsAtZero] using zeroIn
  obtain ⟨delta, positiveDelta, small⟩ := Metric.isOpen_iff.mp aroundZero 0 includesZero
  let size := delta / 2
  have positiveSize : 0 < size := half_pos positiveDelta
  have belongs : size ∈ rates := by
    apply small
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos positiveSize]
    exact half_lt_self positiveDelta
  obtain ⟨first, finiteFirst, _, firstAt⟩ := realizes 0 zeroIn
  obtain ⟨second, finiteSecond, _, secondAt⟩ := realizes (curve size) belongs
  let _ := finiteFirst
  let _ := finiteSecond
  have firstMoments : HasCumulants (SCMCentered reference first)
      (zeroExtend (0 : Theta(reference.reference))) := by
    rw [← firstAt]
    exact cumulants_spec _
  have secondMoments : HasCumulants (SCMCentered reference second)
      (zeroExtend (curve size)) := by
    rw [← secondAt]
    exact cumulants_spec _
  have sameInputs := supplied_eq_of_controlled_rows_eq vertices experimentNodes reference different
    first second (0 : Theta(reference.reference)) (curve size) firstMoments secondMoments
    (invisible_block_contractions reference changed profiles errors size invisible)
  exact ⟨first, second, sameInputs, selected_mass_strict reference changed active within nonsingleton
    profiles errors errorNotOutput size positiveSize first second firstMoments secondMoments⟩

open RationalWitnessWeights CliqueRootRecording

theorem rational_counterpair_of_invisible_block
    (experimentNodes : Experiment → List V) (vertices : Enumerated V)
    (reference : ReferenceValues Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (atLeastTwo : ∀ v, 1 < Fintype.card (Value v))
    (changed : Block (Connected bidirected)) (active : Finset V)
    (within : changed.val ⊆ active) (nonsingleton : 1 < changed.val.card)
    (profiles : V → Valuation Value) (errors : Valuation Value)
    (errorNotOutput : ∀ v ∈ changed.val, errors v ≠ profiles v v)
    (invisible : ∀ row : Valuation Value, (∏ v : ↥changed.val,
      (if rowAt (graph := graph) row v.val = rowAt (graph := graph) (profiles v.val) v.val then
        indicator (row v.val) (profiles v.val v.val) - indicator (row v.val) (errors v.val) else 0 : ℝ)) = 0) :
    ∃ first second : SCM,
      (∃ roots : Presentation first, ∀ r a, IsRational (roots.weight r a)) ∧
      (∃ roots : Presentation second, ∀ r a, IsRational (roots.weight r a)) ∧
      RationalRows first.law ∧ RationalRows second.law ∧
      RealWeights.supplied experimentNodes first = RealWeights.supplied experimentNodes second ∧
      selectedMass profiles active first < selectedMass profiles active second := by
  classical
  let base := fun (v : V) (_ : ParentValues Value graph v) => reference.reference v
  let _ : ∀ v, Nonempty (Value v) := fun v => ⟨reference.reference v⟩
  obtain ⟨region, openRegion, zeroIn, realizes⟩ :=
    open_rational_uniform_cumulants (graph := graph) (bidirected := bidirected) symmetric atLeastTwo base
  let curve := shift (graph := graph) reference.reference changed profiles errors
  have rationalDirection (label : Label (Connected bidirected) (Basis (graph := graph) reference.reference)) :
      IsRational (curve 1 label) := by
    rcases label with ⟨block, index⟩
    by_cases same : block = changed
    · subst block
      simpa only [curve, shift, putBlock_at, Rat.cast_one] using
        rankOne_isRational reference.reference changed.val
          (fun v => rowAt (graph := graph) (profiles v.val) v.val) (fun v => profiles v.val v.val)
          (fun v => errors v.val) 1 index
    · simpa only [curve, shift, putBlock_away _ _ _ same] using isRational_zero
  choose direction directionCast using rationalDirection
  obtain ⟨step, targetIn⟩ := searchRate_in_rational_neighborhood region openRegion zeroIn direction
  let q := searchRate step
  let size : ℝ := q
  have positiveSize : 0 < size := searchRate_pos step
  let target := fun index => q * direction index
  have scale (label : Label (Connected bidirected) (Basis (graph := graph) reference.reference)) :
      curve size label = size * curve 1 label := by
    rcases label with ⟨block, index⟩
    by_cases same : block = changed
    · subst block
      simp only [curve, shift, putBlock_at, SelectedRowPerturbation.rankOne, one_mul]
    · simp only [curve, shift, putBlock_away _ _ _ same, mul_zero]
  have targetCast : (fun index => (target index : ℝ)) = curve size := by
    funext index
    simp only [target, Rat.cast_mul, directionCast]
    exact (scale index).symm
  obtain ⟨first, finiteFirst, firstRoots, firstRows, _, firstAt⟩ := realizes 0 zeroIn
  obtain ⟨second, finiteSecond, secondRoots, secondRows, _, secondAt⟩ := realizes target targetIn
  let _ := finiteFirst
  let _ := finiteSecond
  have firstMoments : HasCumulants (SCMCentered reference first)
      (zeroExtend (0 : Theta(reference.reference))) := by
    have zeroCast : (fun index : Label (Connected bidirected) (Basis (graph := graph) reference.reference) =>
        (((0 : (Label (Connected bidirected) (Basis (graph := graph) reference.reference) → ℚ)) index : ℚ) : ℝ)) =
          (0 : Theta(reference.reference)) := by
      funext index
      exact Rat.cast_zero
    rw [← zeroCast]
    exact firstAt
  have secondMoments : HasCumulants (SCMCentered reference second)
      (zeroExtend (curve size)) := by
    rw [← targetCast]
    exact secondAt
  have sameInputs := supplied_eq_of_controlled_rows_eq vertices experimentNodes reference different
    first second (0 : Theta(reference.reference)) (curve size) firstMoments secondMoments
    (invisible_block_contractions reference changed profiles errors size invisible)
  exact ⟨first, second, firstRoots, secondRoots, firstRows, secondRows, sameInputs,
    selected_mass_strict reference changed active within nonsingleton
      profiles errors errorNotOutput size positiveSize first second firstMoments secondMoments⟩

#print axioms rational_counterpair_of_invisible_block

#print axioms positive_counterpair_of_invisible_block

end CtfLean.InvisibleBlockCounterpair
