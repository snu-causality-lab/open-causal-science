import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RationalCoordinateSection
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RationalUniformCumulants
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EvidenceTauRealization

/-! A real open neighborhood of ordinary kernel cells realizes each
rational point by a positive SCM with rational finite root parameters. -/

namespace CtfLean.EvidenceTauRealization

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open CompleteMomentLabels ControlledCumulantMap ControlledTau TriangularCoordinates
open EvidenceMixedMoments RationalWitnessWeights CliqueRootRecording
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)] [∀ v, DecidableEq (ResponseTable Value graph v)]
variable (bidirected : V → V → Prop)

local notation "KeyAt" => Key (admissible := Connected bidirected) (graph := graph)
local notation "ThetaAt" => fun reference => Label (Connected bidirected) (Basis (graph := graph) reference)

omit [Fintype V] [DecidableEq V] [∀ v, DecidableEq (Value v)] [∀ v, Fintype (ResponseTable Value graph v)]
  [∀ v, DecidableEq (ResponseTable Value graph v)] in
private theorem singletonBaseline_isRational (block : Block (Connected bidirected)) :
    IsRational (singletonBaseline (Value := Value) block) := by
  unfold singletonBaseline
  split
  · exact finset_prod_isRational _ _ (fun vertex _ => isRational_one.div (isRational_nat (Fintype.card (Value vertex.val))))
  · exact isRational_zero

/-- Preserve rationality while realizing actual joint-kernel coordinates.
The neighborhood is open in the usual real coordinate space. -/
theorem attainable_open_actual_tau_with_rational_weights (reference : Valuation Value)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (atLeastTwo : ∀ v, 1 < Fintype.card (Value v))
    (different : ∀ v, ∀ a : Value v, ∃ b, b ≠ a) :
    ∃ region : Set (KeyAt reference → ℝ), ∃ base ∈ region,
      IsOpen region ∧ (∀ i, IsRational (base i)) ∧
      ∀ cells ∈ region, (∀ i, IsRational (cells i)) →
        ∃ m : RealWeights.PositiveModel.{0,0} Value graph bidirected,
          (∃ roots : Presentation m, ∀ r a, IsRational (roots.weight r a)) ∧
          RationalRows m.law ∧ actualTau bidirected reference m = cells := by
  classical
  let _ : ∀ v, Nonempty (Value v) := fun v => ⟨reference v⟩
  obtain ⟨rationalBox, openBox, zeroInBox, realize⟩ :=
    EvidenceCumulants.open_rational_uniform_cumulants (bidirected := bidirected) (graph := graph) symmetric atLeastTwo (fun v _ => reference v)
  let cast : (ThetaAt reference → ℚ) → (ThetaAt reference → ℝ) :=
    fun q i => q i
  have inducing : Topology.IsInducing cast :=
    Topology.IsInducing.piMap (fun _ : ThetaAt reference => Rat.isEmbedding_coe_real.isInducing)
  obtain ⟨realBox, realOpen, boxEq⟩ := inducing.isOpen_iff.mp openBox
  have zeroInReal : (0 : ThetaAt reference → ℝ) ∈ realBox := by
    have zeroPreimage : (0 : ThetaAt reference → ℚ) ∈ cast ⁻¹' realBox := boxEq.symm ▸ zeroInBox
    have castZero : cast 0 = 0 := funext (fun _ => Rat.cast_zero)
    exact castZero ▸ zeroPreimage
  obtain ⟨lift, liftContinuous, liftZero, sectionEq, liftRational⟩ :=
    exists_continuous_rational_section (admissible := Connected bidirected) (graph := graph) reference different
  let baseline : Block (Connected bidirected) → ℝ := singletonBaseline (Value := Value)
  let corr := correction (graph := graph) reference different baseline
  let back := inverse id (rank reference) corr
  let front := forward id (rank reference) corr
  let base := front 0
  let region := (lift ∘ back) ⁻¹' realBox
  have backContinuous : Continuous back := (homeomorph id (rank reference) corr).continuous_invFun
  have triangle := triangular_inverse id (rank reference) corr add_sub_cancel_right sub_add_cancel
  have backBase : back base = 0 := triangle.1 0
  have baseIn : base ∈ region := by
    change lift (back base) ∈ realBox
    rw [backBase, liftZero]
    exact zeroInReal
  have nonempty (b : Block (Connected bidirected)) : b.val.Nonempty := b.property.1
  have frontRows (a : KeyAt reference → ℝ) :
      (fun i => rowMoment reference different baseline a i.1 (cornerValuation reference i.1.val i.2)) =
        front a := rowMoment_eq_triangular reference different baseline nonempty a
  refine ⟨region, base, baseIn, realOpen.preimage (liftContinuous.comp backContinuous), ?_, ?_⟩
  · intro i
    change IsRational (front 0 i)
    rw [← frontRows]
    exact rowMoment_isRational reference different baseline (singletonBaseline_isRational bidirected)
      0 (fun _ => isRational_zero) i.1 _
  · intro cells inRegion cellsRational
    let controlled := back cells
    let centered := lift controlled
    have rationalControl (i : KeyAt reference) : IsRational (controlled i) :=
      inverse_joint_cells_isRational reference different baseline (singletonBaseline_isRational bidirected)
        nonempty cells cellsRational i
    choose q qCast using liftRational controlled rationalControl
    have qCastAll : cast q = centered := funext qCast
    have qBox : q ∈ rationalBox := by
      rw [← boxEq]
      change cast q ∈ realBox
      rw [qCastAll]
      exact inRegion
    obtain ⟨m, finiteState, roots, rows, _, hasCumulants⟩ := realize q qBox
    let _ := finiteState
    have atCells := actualTau_eq_joint_coordinate bidirected reference different m (cast q) hasCumulants
    have controlledEq : (fun i => coordinateMap reference (cast q) i.1 i.2) = controlled := by
      rw [qCastAll]
      exact sectionEq controlled
    refine ⟨m, roots, rows, atCells.trans ?_⟩
    unfold jointCoordinate
    change (fun i => rowMoment reference different baseline _ i.1 (cornerValuation reference i.1.val i.2)) = cells
    rw [controlledEq, frontRows]
    exact triangle.2 cells

#print axioms attainable_open_actual_tau_with_rational_weights

end CtfLean.EvidenceTauRealization
