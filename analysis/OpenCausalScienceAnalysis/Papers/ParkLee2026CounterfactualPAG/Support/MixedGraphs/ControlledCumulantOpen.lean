import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ControlledCumulantMap
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Monoid

namespace CtfLean.ControlledCumulantMap

open WorldTerms FiniteExogenous CompleteMomentLabels Set
open scoped Topology BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} {graph : Graph V}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable {admissible : Finset V → Prop}

private abbrev Domain (reference : Valuation Value) :=
  Label admissible (Basis (graph := graph) reference) → ℝ

private abbrev Range (reference : Valuation Value) :=
  (B : Block admissible) → Corner (graph := graph) reference B.val → ℝ

theorem coordinateMap_add (reference : Valuation Value)
    (x y : Domain (graph := graph) (admissible := admissible) reference) :
    coordinateMap reference (x + y) = coordinateMap reference x + coordinateMap reference y := by
  classical
  funext B corner
  change blockMap reference B.val (fun i => x ⟨B, i⟩ + y ⟨B, i⟩)
      (cornerValuation reference B.val corner) =
    blockMap reference B.val (fun i => x ⟨B, i⟩) (cornerValuation reference B.val corner) +
    blockMap reference B.val (fun i => y ⟨B, i⟩) (cornerValuation reference B.val corner)
  simp only [blockMap, add_mul, Finset.sum_add_distrib]

theorem coordinateMap_smul (reference : Valuation Value) (scalar : ℝ)
    (x : Domain (graph := graph) (admissible := admissible) reference) :
    coordinateMap reference (scalar • x) = scalar • coordinateMap reference x := by
  classical
  funext B corner
  change blockMap reference B.val (fun i => scalar * x ⟨B, i⟩)
      (cornerValuation reference B.val corner) =
    scalar * blockMap reference B.val (fun i => x ⟨B, i⟩) (cornerValuation reference B.val corner)
  simp only [blockMap, mul_assoc, Finset.mul_sum]

theorem coordinateMap_zero (reference : Valuation Value) :
    coordinateMap (graph := graph) (admissible := admissible) (K := ℝ) reference 0 = 0 := by
  classical
  funext B corner
  change blockMap reference B.val (fun _ => (0 : ℝ)) (cornerValuation reference B.val corner) = 0
  simp [blockMap]

omit [∀ v, Fintype (ResponseTable Value graph v)] in
theorem coordinateLift_continuous (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a) :
    Continuous (coordinateLift (graph := graph) (admissible := admissible) (K := ℝ) reference different) := by
  classical
  apply continuous_pi
  intro label
  unfold coordinateLift blockLift
  apply continuous_finsetSum
  intro corner _
  have evalAt : Continuous (fun x : Range (graph := graph) (admissible := admissible) reference =>
      x label.1 corner) :=
    (continuous_apply corner).comp (continuous_apply label.1)
  exact evalAt.mul continuous_const

omit [∀ v, Fintype (ResponseTable Value graph v)] in
theorem coordinateLift_zero (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a) :
    coordinateLift (graph := graph) (admissible := admissible) (K := ℝ) reference different 0 = 0 := by
  classical
  funext label
  unfold coordinateLift blockLift
  change (∑ _, (0 : ℝ) * _) = 0
  simp

theorem coordinateMap_coordinateLift (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (kappa : Range (graph := graph) (admissible := admissible) reference) :
    coordinateMap reference (coordinateLift reference different kappa) = kappa := by
  funext B corner
  exact block_right_inverse reference different B.val (kappa B) corner

/-- The explicit continuous section maps sufficiently small changes in the
controlled coordinates to small changes of the full cumulant vector. -/
theorem coordinateMap_isOpenMap (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a) :
    IsOpenMap (coordinateMap (graph := graph) (admissible := admissible) (K := ℝ) reference) := by
  intro source openSource
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, hx, map_x⟩
  let sectionAt : Range (graph := graph) (admissible := admissible) reference →
      Domain (graph := graph) (admissible := admissible) reference :=
    fun z => x + coordinateLift reference different (z - y)
  have continuousSection : Continuous sectionAt :=
    continuous_const.add ((coordinateLift_continuous reference different).comp
      (continuous_id.sub continuous_const))
  have sectionAt_y : sectionAt y = x := by
    unfold sectionAt
    rw [sub_self, coordinateLift_zero, add_zero]
  have neighborhood : sectionAt ⁻¹' source ∈ 𝓝 y :=
    (openSource.preimage continuousSection).mem_nhds (by
      simpa only [mem_preimage, sectionAt_y] using hx)
  refine Filter.mem_of_superset neighborhood ?_
  intro z hz
  refine ⟨sectionAt z, hz, ?_⟩
  unfold sectionAt
  rw [coordinateMap_add, map_x, coordinateMap_coordinateLift]
  rw [add_comm, sub_add_cancel]

/-- Any open set of attainable full cumulants induces an open set of
attainable values of the independent controlled cumulants. -/
theorem attainable_open_corner_coordinates (reference : Valuation Value)
    (different : ∀ v : V, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (source : Set (Domain (graph := graph) (admissible := admissible) reference))
    (openSource : IsOpen source) (containsZero : 0 ∈ source) :
    ∃ target : Set (Range (graph := graph) (admissible := admissible) reference),
      IsOpen target ∧ (0 : Range (graph := graph) (admissible := admissible) reference) ∈ target ∧
        ∀ kappa ∈ target, ∃ theta ∈ source, coordinateMap reference theta = kappa := by
  refine ⟨coordinateMap reference '' source, coordinateMap_isOpenMap reference different _ openSource,
    ⟨0, containsZero, coordinateMap_zero reference⟩, ?_⟩
  intro _ attained
  exact attained

#print axioms coordinateMap_add
#print axioms coordinateMap_smul
#print axioms coordinateMap_isOpenMap
#print axioms attainable_open_corner_coordinates

end CtfLean.ControlledCumulantMap
