import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ReducedRatio
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Basic.Finite.Sum
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic

/-! The portion of Evidence Appendix F's necessity argument that takes
place in the real coordinate space. Realization by causal models is separate. -/

namespace CtfLean.OpenRatio

open MvPolynomial

variable {Coordinates : Type*} [Finite Coordinates]

theorem polynomials_eq_of_eval_eq_on_open
    {left right : MvPolynomial Coordinates ℝ} {region : Set (Coordinates → ℝ)}
    (nonempty : region.Nonempty) (isOpen : IsOpen region)
    (equal : ∀ point ∈ region, eval point left = eval point right) : left = right := by
  obtain ⟨point, hPoint⟩ := nonempty
  obtain ⟨box, hBox, hSubset⟩ := isOpen_pi_iff'.mp isOpen point hPoint
  have hInfinite (coordinate : Coordinates) : (box coordinate).Infinite := by
    obtain ⟨a, b, hab, hInterval⟩ :=
      (hBox coordinate).1.exists_Ioo_subset ⟨point coordinate, (hBox coordinate).2⟩
    exact (Set.Ioo_infinite hab).mono hInterval
  exact MvPolynomial.funext_set box hInfinite (fun p hp => equal p (hSubset hp))

/-- If the ratio is constant when the other coordinates are held fixed
on a nonempty open region, its cross-multiplied partial derivative vanishes. -/
theorem cross_derivative_eq_of_fiber_constancy
    (coordinate : Coordinates) (numerator denominator : MvPolynomial Coordinates ℝ)
    (region : Set (Coordinates → ℝ)) (nonempty : region.Nonempty) (isOpen : IsOpen region)
    (denominator_ne_zero : ∀ point ∈ region, eval point denominator ≠ 0)
    (constant_on_fibers : ∀ left ∈ region, ∀ right ∈ region,
      (∀ i ≠ coordinate, left i = right i) →
      eval left numerator / eval left denominator = eval right numerator / eval right denominator) :
    pderiv coordinate numerator * denominator = numerator * pderiv coordinate denominator := by
  classical
  let left : Coordinates → Coordinates ⊕ Unit := Sum.inl
  let right : Coordinates → Coordinates ⊕ Unit := fun i =>
    if i = coordinate then Sum.inr () else Sum.inl i
  let diagonal : Coordinates ⊕ Unit → Coordinates := Sum.elim id (fun _ => coordinate)
  have left_diagonal : diagonal ∘ left = id := rfl
  have right_diagonal : diagonal ∘ right = id := by
    funext i
    by_cases hi : i = coordinate
    · subst i
      simp [right, diagonal]
    · simp [right, diagonal, hi]
  have right_injective : Function.Injective right :=
    (show Function.LeftInverse diagonal right from congrFun right_diagonal).injective

  let pairedRegion : Set ((Coordinates ⊕ Unit) → ℝ) :=
    {point | point ∘ left ∈ region ∧ point ∘ right ∈ region}
  have paired_open : IsOpen pairedRegion := by
    exact (isOpen.preimage (continuous_pi fun i => continuous_apply (left i))).inter
      (isOpen.preimage (continuous_pi fun i => continuous_apply (right i)))
  have paired_nonempty : pairedRegion.Nonempty := by
    obtain ⟨point, hp⟩ := nonempty
    refine ⟨point ∘ diagonal, ?_⟩
    change (point ∘ diagonal) ∘ left ∈ region ∧ (point ∘ diagonal) ∘ right ∈ region
    rw [Function.comp_assoc, Function.comp_assoc, left_diagonal, right_diagonal, Function.comp_id]
    exact ⟨hp, hp⟩

  have hCross : rename right numerator * rename left denominator =
      rename left numerator * rename right denominator := by
    apply polynomials_eq_of_eval_eq_on_open paired_nonempty paired_open
    intro point hp
    change point ∘ left ∈ region ∧ point ∘ right ∈ region at hp
    have same_coords (i : Coordinates) (hi : i ≠ coordinate) :
        (point ∘ left) i = (point ∘ right) i := by
      simp [left, right, hi]
    have ratio := constant_on_fibers (point ∘ left) hp.1 (point ∘ right) hp.2 same_coords
    exact (by
      simp only [map_mul, eval_rename]
      exact ((div_eq_div_iff (denominator_ne_zero _ hp.1) (denominator_ne_zero _ hp.2)).mp ratio).symm)

  have left_derivative (p : MvPolynomial Coordinates ℝ) :
      pderiv (Sum.inr ()) (rename left p) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    obtain ⟨i, _, hi⟩ := mem_vars_rename left p h
    cases hi
  have right_derivative (p : MvPolynomial Coordinates ℝ) :
      pderiv (Sum.inr ()) (rename right p) = rename right (pderiv coordinate p) := by
    have at_coordinate : right coordinate = Sum.inr () := by simp [right]
    exact at_coordinate ▸ pderiv_rename right_injective coordinate p

  have derivative := congrArg (pderiv (Sum.inr ())) hCross
  simp only [pderiv_mul, left_derivative, right_derivative, mul_zero, zero_mul, add_zero,
    zero_add] at derivative
  have projected := congrArg (rename diagonal) derivative
  simpa only [map_mul, rename_rename, right_diagonal, left_diagonal, rename_id_apply] using projected

/-- A surviving variable in a coprime factor of the ratio supplies
two defined points agreeing on all other coordinates. -/
theorem differing_ratio_on_a_fiber
    (coordinate : Coordinates) {numerator denominator : MvPolynomial Coordinates ℝ}
    (hNumerator : numerator ≠ 0) (hDenominator : denominator ≠ 0)
    (hCoprime : IsRelPrime numerator denominator)
    (hSurvives : coordinate ∈ numerator.vars ∨ coordinate ∈ denominator.vars)
    {region : Set (Coordinates → ℝ)} (nonempty : region.Nonempty) (isOpen : IsOpen region)
    (denominator_ne_zero : ∀ point ∈ region, eval point denominator ≠ 0) :
    ∃ left ∈ region, ∃ right ∈ region,
      (∀ i ≠ coordinate, left i = right i) ∧
      eval left numerator / eval left denominator ≠ eval right numerator / eval right denominator := by
  classical
  by_contra! noWitness
  have hCross := cross_derivative_eq_of_fiber_constancy coordinate numerator denominator region
    nonempty isOpen denominator_ne_zero noWitness
  have hOmit := ReducedRatio.reduced_ratio_omits_stationary_coordinate coordinate hNumerator
    hDenominator hCoprime hCross
  exact hSurvives.elim hOmit.1 hOmit.2

/-- Compose the coordinate-space witness with a realization by admissible models.
The realization must map every point in the region to its complete source and target. -/
theorem model_counterpair_of_surviving_coordinate
    (coordinate : Coordinates) {numerator denominator : MvPolynomial Coordinates ℝ}
    (hNumerator : numerator ≠ 0) (hDenominator : denominator ≠ 0)
    (hCoprime : IsRelPrime numerator denominator)
    (hSurvives : coordinate ∈ numerator.vars ∨ coordinate ∈ denominator.vars)
    {region : Set (Coordinates → ℝ)} (nonempty : region.Nonempty) (isOpen : IsOpen region)
    (denominator_ne_zero : ∀ point ∈ region, eval point denominator ≠ 0)
    {Model Source : Type*} (defined : Model → Prop) (source : Model → Source)
    (target : Model → ℝ) (sourceAt : (Coordinates → ℝ) → Source)
    (source_eq : ∀ left ∈ region, ∀ right ∈ region,
      (∀ i ≠ coordinate, left i = right i) → sourceAt left = sourceAt right)
    (realization : ∀ point ∈ region, ∃ model, defined model ∧ source model = sourceAt point ∧
      target model = eval point numerator / eval point denominator) :
    ∃ model₁ model₂, defined model₁ ∧ defined model₂ ∧
      source model₁ = source model₂ ∧ target model₁ ≠ target model₂ := by
  obtain ⟨left, hl, right, hr, hCoords, hContrast⟩ :=
    differing_ratio_on_a_fiber coordinate hNumerator hDenominator hCoprime hSurvives
      nonempty isOpen denominator_ne_zero
  obtain ⟨model₁, hd₁, hs₁, ht₁⟩ := realization left hl
  obtain ⟨model₂, hd₂, hs₂, ht₂⟩ := realization right hr
  refine ⟨model₁, model₂, hd₁, hd₂, ?_, ?_⟩
  · rw [hs₁, hs₂, source_eq left hl right hr hCoords]
  · rw [ht₁, ht₂]
    exact hContrast

#print axioms polynomials_eq_of_eval_eq_on_open
#print axioms differing_ratio_on_a_fiber
#print axioms model_counterpair_of_surviving_coordinate

end CtfLean.OpenRatio
