import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.StrictPrecision

namespace NPAdjustment.JointWitness

open scoped BigOperators

variable {Index : Type*} {Level : Index → Type*}

/-- Any two action cells are related by coordinatewise permutations, even
when the coordinates have different alphabets. -/
theorem coordinate_relabeling (a b : ∀ i, Level i) :
    ∃ e : ∀ i, Level i ≃ Level i, (∀ i, e i (a i) = b i) ∧
      (∀ i, (e i).symm (b i) = a i) := by
  classical
  refine ⟨fun i => Equiv.swap (a i) (b i), fun i => Equiv.swap_apply_left _ _, ?_⟩
  intro i
  apply (Equiv.swap (a i) (b i)).injective
  simp

variable [Fintype Index] [DecidableEq Index] [∀ i, Fintype (Level i)]

noncomputable def jointMass (p : ∀ i, Level i → ℝ) (a : ∀ i, Level i) : ℝ :=
  ∏ i, p i (a i)

omit [Fintype Index] in
private theorem positiveProd (s : Finset Index) (f : Index → ℝ)
    (positive : ∀ i, 0 < f i) : 0 < ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact mul_pos (positive i) ih

omit [∀ i, Fintype (Level i)] in
private theorem jointMass_positive (p : ∀ i, Level i → ℝ)
    (hp : ∀ i x, 0 < p i x) (a : ∀ i, Level i) : 0 < jointMass p a :=
  positiveProd Finset.univ (fun i => p i (a i)) (fun i => hp i (a i))

private theorem jointMass_normalized (p : ∀ i, Level i → ℝ)
    (hp : ∀ i, ∑ x, p i x = 1) : ∑ a, jointMass p a = 1 := by
  classical
  unfold jointMass
  rw [← Fintype.prod_sum (fun i x => p i x)]
  simp [hp]

/-- Two distinct positive products cannot both cancel the same nonzero contrast. -/
theorem contrastPenalty_pos_of_distinct_products
    (coeff : (∀ i, Level i) → ℝ) (nonzero : ∃ a, coeff a ≠ 0)
    (p q : ∀ i, Level i → ℝ)
    (hp : ∀ i x, 0 < p i x) (hq : ∀ i x, 0 < q i x)
    (sp : ∀ i, ∑ x, p i x = 1) (sq : ∀ i, ∑ x, q i x = 1)
    (different : ∃ a, jointMass p a ≠ jointMass q a) :
    0 < contrastPenalty coeff (jointMass p) ∨ 0 < contrastPenalty coeff (jointMass q) := by
  classical
  by_cases positive : 0 < contrastPenalty coeff (jointMass p)
  · exact Or.inl positive
  right
  have hpp := jointMass_positive p hp
  have hqq := jointMass_positive q hq
  have hsp := jointMass_normalized p sp
  have hsq := jointMass_normalized q sq
  have zero : contrastPenalty coeff (jointMass p) = 0 :=
    le_antisymm (le_of_not_gt positive) (contrastPenalty_nonneg coeff _ hpp hsp)
  have shape := (contrastPenalty_zero_iff coeff _ hpp hsp).1 zero
  have total : (∑ a, coeff a) ≠ 0 := by
    intro h
    obtain ⟨a, ha⟩ := nonzero
    exact ha (by simpa [h] using shape a)
  obtain ⟨a, ha⟩ := different
  apply contrastPenalty_pos_of_mismatch coeff _ hqq hsq
  refine ⟨a, ?_⟩
  intro h
  exact ha (mul_left_cancel₀ total ((shape a).symm.trans h))

/-- A nonzero fixed contrast has a noncancelling positive product assignment
if at least one treatment coordinate has two levels. -/
theorem exists_non_cancelling_product
    (j : Index) (x y : Level j) (hxy : x ≠ y)
    (coeff : (∀ i, Level i) → ℝ) (nonzero : ∃ a, coeff a ≠ 0) :
    ∃ p : ∀ i, Level i → ℝ, (∀ i z, 0 < p i z) ∧
      (∀ i, ∑ z, p i z = 1) ∧ 0 < contrastPenalty coeff (jointMass p) := by
  classical
  let a₀ := Classical.choose nonzero
  have cardPositive (i : Index) : (0 : ℝ) < Fintype.card (Level i) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a₀ i⟩)
  let p : ∀ i, Level i → ℝ := fun i _ => (Fintype.card (Level i) : ℝ)⁻¹
  have hp : ∀ i z, 0 < p i z := fun i _ => inv_pos.mpr (cardPositive i)
  have sp : ∀ i, ∑ z, p i z = 1 := by
    intro i
    simp [p, nsmul_eq_mul, ne_of_gt (cardPositive i)]
  let alt : Level j → ℝ := fun z =>
    p j z + (if z = x then p j y / 2 else 0) - (if z = y then p j y / 2 else 0)
  have halt (z : Level j) : 0 < alt z := by
    by_cases hzx : z = x
    · subst z
      simp only [alt, ite_true, hxy, ite_false, sub_zero]
      linarith [hp j x, hp j y]
    · by_cases hzy : z = y
      · subst z
        simp only [alt, hxy.symm, ite_false, ite_true, add_zero]
        linarith [hp j y]
      · simpa [alt, hzx, hzy] using hp j z
  have salt : ∑ z, alt z = 1 := by
    simp [alt, Finset.sum_sub_distrib, Finset.sum_add_distrib, sp]
  let q : ∀ i, Level i → ℝ := Function.update p j alt
  have hq : ∀ i z, 0 < q i z := by
    intro i z
    by_cases h : i = j
    · subst i
      simpa only [q, Function.update_self] using halt z
    · simpa only [q, Function.update_of_ne h] using hp i z
  have sq : ∀ i, ∑ z, q i z = 1 := by
    intro i
    by_cases h : i = j
    · subst i
      simpa only [q, Function.update_self] using salt
    · simpa only [q, Function.update_of_ne h] using sp i
  let a := Function.update a₀ j x
  have ha : a j = x := Function.update_self _ _ _
  have restEq : (∏ i ∈ Finset.univ.erase j, q i (a i)) =
      ∏ i ∈ Finset.univ.erase j, p i (a i) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp only [q, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have restPos : 0 < ∏ i ∈ Finset.univ.erase j, p i (a i) :=
    positiveProd (Finset.univ.erase j) (fun i => p i (a i)) (fun i => hp i (a i))
  have hdiff : jointMass p a ≠ jointMass q a := by
    unfold jointMass
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), restEq, ha]
    intro h
    have hcoord := mul_right_cancel₀ (ne_of_gt restPos) h
    simp only [q, Function.update_self, alt, ite_true, hxy, ite_false, sub_zero] at hcoord
    linarith [hp j y]
  obtain h | h := contrastPenalty_pos_of_distinct_products coeff nonzero p q hp hq sp sq
    ⟨a, hdiff⟩
  · exact ⟨p, hp, sp, h⟩
  · exact ⟨q, hq, sq, h⟩

/-- The shared outcome signal has a strict variance gain under an independent
assignment with positive mass at every joint action. -/
theorem shared_signal_strict_precision_product {Stratum : Type*} [Fintype Stratum]
    (j : Index) (x y : Level j) (hxy : x ≠ y)
    (coeff mc : (∀ i, Level i) → ℝ) (nonzero : ∃ a, coeff a ≠ 0)
    (w signal : Stratum → ℝ) (vf : Stratum → (∀ i, Level i) → ℝ)
    (slope signalVar center : ℝ) (slopeNonzero : slope ≠ 0) (positiveVar : 0 < signalVar)
    (normalized : ∑ d, w d = 1) (signalMean : average w signal = 0)
    (squareMean : average w (fun d => signal d ^ 2) = signalVar) :
    ∃ p : ∀ i, Level i → ℝ, (∀ i z, 0 < p i z) ∧ (∀ i, ∑ z, p i z = 1) ∧
      let mass := jointMass p
      let mf := fun d a => mc a + slope * signal d
      let vc := fun a => average w (fun d => vf d a + (mf d a - mc a) ^ 2)
      average w (fun d => varianceStratum coeff mass (mf d) (vf d) center) <
        varianceStratum coeff mass mc vc center := by
  classical
  obtain ⟨p, hp, hnorm, hpenalty⟩ := exists_non_cancelling_product j x y hxy coeff nonzero
  refine ⟨p, hp, hnorm, ?_⟩
  dsimp only
  apply sub_pos.mp
  rw [shared_signal_precision_gap coeff (jointMass p) mc w signal vf slope signalVar center
    normalized signalMean squareMean]
  exact mul_pos (mul_pos (sq_pos_of_ne_zero slopeNonzero) positiveVar) hpenalty

end NPAdjustment.JointWitness

#print axioms NPAdjustment.JointWitness.coordinate_relabeling
#print axioms NPAdjustment.JointWitness.contrastPenalty_pos_of_distinct_products
#print axioms NPAdjustment.JointWitness.exists_non_cancelling_product
#print axioms NPAdjustment.JointWitness.shared_signal_strict_precision_product
