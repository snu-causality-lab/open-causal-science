import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RationalActualTau
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.UnavailableTauCellWitness

/-! Perturb one unavailable rational kernel coordinate and retain an
actual positive witness with rational roots and finite weights. -/

namespace CtfLean.UnavailableTauCellWitness

open WorldTerms FiniteExogenous KernelSemantics CompleteMomentLabels
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource SourceCoordinates
open ControlledTau EvidenceTauRealization SourceTauCoordinates RestrictedTauKernels
open RationalWitnessWeights CliqueRootRecording

variable {V : Type} [Fintype V] [DecidableEq V] {Experiment : Type}
variable {Value : V → Type} {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}
variable [∀ x, Fintype (Value x)] [∀ x, DecidableEq (Value x)]
variable [∀ x, Fintype (ResponseTable Value graph x)]
variable [∀ x, DecidableEq (ResponseTable Value graph x)]

private abbrev JointKey (reference : Valuation Value) :=
  Key (admissible := Connected bidirected) (graph := graph) reference

private abbrev SCM (Value : V → Type) (graph : WorldTerms.Graph V) (bidirected : V → V → Prop) :=
  RealWeights.PositiveModel.{0,0} Value graph bidirected

private theorem rational_axis_shift {Index : Type} (region : Set (Index → ℝ))
    (openRegion : IsOpen region) (base : Index → ℝ) (baseIn : base ∈ region)
    (rational : ∀ i, IsRational (base i)) (axis : Index) :
    ∃ shift ∈ region, (∀ i, IsRational (shift i)) ∧
      (∀ i, i ≠ axis → base i = shift i) ∧ base axis ≠ shift axis := by
  classical
  let line (t : ℝ) (i : Index) : ℝ := base i + if i = axis then t else 0
  have continuousLine : Continuous line := by
    apply continuous_pi
    intro i
    unfold line
    by_cases h : i = axis
    · simp only [ite_eq_left h]
      fun_prop
    · simpa only [ite_eq_right h, add_zero] using (continuous_const : Continuous (fun _ : ℝ => base i))
  have zeroIn : (0 : ℝ) ∈ line ⁻¹' region := by
    change line 0 ∈ region
    have same : line 0 = base := by funext i; simp [line]
    rw [same]
    exact baseIn
  obtain ⟨delta, positive, around⟩ := Metric.isOpen_iff.mp (openRegion.preimage continuousLine) 0 zeroIn
  obtain ⟨step, small⟩ := exists_nat_one_div_lt positive
  let q := searchRate step
  have qpos : 0 < (q : ℝ) := searchRate_pos step
  have qsmall : (q : ℝ) < delta := by
    rw [show (q : ℝ) = 1 / ((step : ℝ) + 1) from searchRate_cast step]
    exact small
  have qIn : (q : ℝ) ∈ Metric.ball (0 : ℝ) delta := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos qpos]
    exact qsmall
  refine ⟨line (q : ℝ), around qIn, ?_, ?_, ?_⟩
  · intro i
    apply (rational i).add
    split
    · exact isRational_rat q
    · exact isRational_zero
  · intro i different
    simp only [line, ite_eq_right different, add_zero]
  · change base axis ≠ base axis + if axis = axis then (q : ℝ) else 0
    rw [ite_eq_left rfl]
    exact ne_of_lt (lt_add_of_pos_right _ qpos)

/-- When a connected district is unavailable, each selected nonreference
sink corner of its ordinary kernel can vary on a fiber of the supplied kernels.
Any disjoint retaining set has the same ordinary kernel in the two models. -/
theorem unavailable_district_kernel_counterpair_with_rational_weights
    (experimentNodes : Experiment → List V) (vertices : Enumerated V)
    (reference : ReferenceValues Value)
    (different : ∀ v, ∀ a : Value v, ∃ b, b ≠ a)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (atLeastTwo : ∀ v, 1 < Fintype.card (Value v))
    {retained block : V → Prop} (district : District (ambient graph bidirected) retained block)
    (unavailable : ¬ IsSuppliedIntrinsic graph bidirected experimentNodes block)
    (targetRow : Valuation Value)
    (nonreference : ∀ v, SinkKernels.IsSink graph block v → targetRow v ≠ reference.reference v) :
    ∃ first second : SCM Value graph bidirected,
      (∃ roots : Presentation first, ∀ r a, IsRational (roots.weight r a)) ∧
      (∃ roots : Presentation second, ∀ r a, IsRational (roots.weight r a)) ∧
      RationalRows first.law ∧ RationalRows second.law ∧
      RealWeights.supplied experimentNodes first = RealWeights.supplied experimentNodes second ∧
      kernelMass first.mechanism.toModel first.law block targetRow ≠
        kernelMass second.mechanism.toModel second.law block targetRow ∧
      ∀ other : V → Prop, (∀ v, other v → ¬ block v) → ∀ row,
        kernelMass first.mechanism.toModel first.law other row =
          kernelMass second.mechanism.toModel second.law other row := by
  classical
  let synthetic := retainingExperiment retained
  let cell : RealWeights.IntrinsicCell graph bidirected synthetic reference :=
    ⟨block, district_intrinsic_in_retainingExperiment district, targetRow, nonreference⟩
  let axis : JointKey (graph := graph) (bidirected := bidirected) reference.reference := cellKey cell
  have blockAt (v : V) : v ∈ axis.1.val ↔ block v := mem_cellKey cell v
  have missing (actual : RealWeights.IntrinsicCell graph bidirected experimentNodes reference) :
      cellKey actual ≠ axis := by
    intro same
    have available := (available_tau_keys_iff (experimentNodes := experimentNodes)
      (reference := reference) axis).mp ⟨actual, same⟩
    have blockEquality : (fun v => v ∈ axis.1.val) = block :=
      funext fun v => propext (blockAt v)
    exact unavailable (blockEquality ▸ available)

  obtain ⟨region, base, baseIn, isOpen, rationalBase, realize⟩ :=
    attainable_open_actual_tau_with_rational_weights (graph := graph) bidirected reference.reference
      symmetric atLeastTwo different
  obtain ⟨shift, shiftIn, rationalShift, agrees, axisDiff⟩ :=
    rational_axis_shift region isOpen base baseIn rationalBase axis
  obtain ⟨first, firstRoots, firstRows, firstTau⟩ := realize base baseIn rationalBase
  obtain ⟨second, secondRoots, secondRows, secondTau⟩ := realize shift shiftIn rationalShift
  refine ⟨first, second, firstRoots, secondRoots, firstRows, secondRows, ?_, ?_, ?_⟩
  · apply (supplied_eq_iff_available_tau_eq (experimentNodes := experimentNodes)
      (reference := reference) vertices first second).mpr
    intro actual
    rw [firstTau, secondTau]
    exact agrees _ (missing actual)
  · have leftIsAxis : kernelMass first.mechanism.toModel first.law block targetRow =
        actualTau bidirected reference.reference first axis :=
      intrinsic_cell_eq_tau first cell
    have rightIsAxis : kernelMass second.mechanism.toModel second.law block targetRow =
        actualTau bidirected reference.reference second axis :=
      intrinsic_cell_eq_tau second cell
    rw [leftIsAxis, rightIsAxis, firstTau, secondTau]
    exact axisDiff
  · intro other disjoint
    apply kernel_eq_of_tau_agreement_within vertices reference other first second
    intro key inside
    have distinct : key ≠ axis := by
      intro equal
      obtain ⟨v, belongs⟩ := axis.1.property.1
      exact disjoint v (inside v (equal.symm ▸ belongs)) ((blockAt v).mp belongs)
    rw [firstTau, secondTau]
    exact agrees _ distinct

#print axioms unavailable_district_kernel_counterpair_with_rational_weights

end CtfLean.UnavailableTauCellWitness
