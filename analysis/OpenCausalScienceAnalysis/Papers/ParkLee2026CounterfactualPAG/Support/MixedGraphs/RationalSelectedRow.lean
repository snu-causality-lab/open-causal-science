import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RationalUniformCumulants
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SelectedRowPerturbation

/-! Rationality of the selected rank-one cumulant direction and a
prescribed positive rational ray inside a neighborhood of zero. -/

namespace CtfLean.RationalWitnessWeights

open WorldTerms FiniteExogenous ControlledCumulantMap SelectedRowPerturbation
open scoped BigOperators

theorem searchRate_in_rational_neighborhood {I : Type} (box : Set (I → ℚ))
    (openBox : IsOpen box) (zeroIn : 0 ∈ box) (direction : I → ℚ) :
    ∃ step : ℕ, (fun i => searchRate step * direction i) ∈ box := by
  let ray (q : ℚ) (i : I) := q * direction i
  have continuousRay : Continuous ray := continuous_pi fun _ => continuous_id.mul continuous_const
  have origin : ray 0 ∈ box := by
    have isZero : ray 0 = 0 := funext fun i => zero_mul _
    rw [isZero]
    exact zeroIn
  have originIn : (0 : ℚ) ∈ ray ⁻¹' box := origin
  obtain ⟨delta, positive, around⟩ := Metric.isOpen_iff.mp (openBox.preimage continuousRay) 0 originIn
  obtain ⟨step, small⟩ := exists_nat_one_div_lt positive
  have inBall : searchRate step ∈ Metric.ball (0 : ℚ) delta := by
    rw [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero, abs_of_pos (searchRate_pos step), searchRate_cast]
    exact small
  exact ⟨step, around inBall⟩

section Lift
variable {R A : Type} [DecidableEq R] [DecidableEq A] [DecidableEq (R → A)]

private def bumpedTable (reference newValue : A) (row : R) : R → A :=
  fun r => if r = row then newValue else reference

omit [DecidableEq A] [DecidableEq (R → A)] in
private theorem bumpedTable_ne (reference newValue : A) (row : R) (different : newValue ≠ reference) :
    bumpedTable reference newValue row ≠ fun _ => reference := by
  intro same
  apply different
  simpa [bumpedTable] using congrFun same row

private def bumpWeight {K : Type} [Zero K] [One K]
    (reference newValue : A) (row : R) (index : Index R reference) : K :=
  if same : newValue = reference then 0 else
    if index = ⟨bumpedTable reference newValue row, bumpedTable_ne reference newValue row same⟩ then 1 else 0

omit [DecidableEq (R → A)] in
private theorem cast_bumpWeight (reference newValue : A) (row : R) (index : Index R reference)
    [DecidableEq (R → A)] :
    ((bumpWeight (K := ℚ) reference newValue row index : ℚ) : ℝ) =
      bumpWeight (K := ℝ) reference newValue row index := by
  unfold bumpWeight
  by_cases same : newValue = reference
  · simp only [dite_eq_left same, Rat.cast_zero]
  · simp only [dite_eq_right same]
    split <;> simp

private theorem localLift_isRational
    (reference : A) (row : R) (plus minus : A) (index : Index R reference) :
    IsRational (localLift (K := ℝ) reference row plus minus index) := by
  unfold localLift
  change IsRational (bumpWeight reference plus row index - bumpWeight reference minus row index)
  exact (show IsRational (bumpWeight reference plus row index) from ⟨_, cast_bumpWeight reference plus row index⟩).sub
    ⟨_, cast_bumpWeight reference minus row index⟩
end Lift

variable {V : Type} [DecidableEq V] {Value : V → Type} {graph : Graph V}
variable [∀ v, DecidableEq (Value v)] [∀ v, Fintype (ResponseTable Value graph v)]

omit [DecidableEq V] [∀ v, Fintype (ResponseTable Value graph v)] in
theorem rankOne_isRational (reference : Valuation Value) (block : Finset V)
    (rows : (v : ↥block) → Row (graph := graph) (Value := Value) v.val)
    (plus minus : (v : ↥block) → Value v.val)
    (rate : ℚ) (index : (v : ↥block) → Basis (graph := graph) reference v.val) :
    IsRational (rankOne reference block rows plus minus (rate : ℝ) index) := by
  classical
  unfold rankOne
  exact (isRational_rat rate).mul (finset_prod_isRational _ _ fun v _ =>
    localLift_isRational (reference v.val) (rows v) (plus v) (minus v) (index v))

#print axioms searchRate_in_rational_neighborhood
#print axioms rankOne_isRational

end CtfLean.RationalWitnessWeights
