import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointParityFiniteLaw

/-! Selecting distinct binary noise coordinates preserves their fair product law. -/

namespace NPAdjustment.JointParity

open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

theorem selected_bits_mass (select : J ↪ I) (b : J → Bool) :
    (∑ c : I → Bool, if (fun j => c (select j)) = b then
      ∏ _ : I, (2 : ℝ)⁻¹ else 0) =
      ∏ _ : J, (2 : ℝ)⁻¹ := by
  classical
  let limited (i : I) (v : Bool) : ℝ :=
    if ∀ j, select j = i → v = b j then (2 : ℝ)⁻¹ else 0
  let used : Finset I := Finset.univ.image select
  have limited_used (j : J) :
      (∑ v, limited (select j) v) = (2 : ℝ)⁻¹ := by
    simp [limited, Finset.sum_ite_eq']
  have limited_unused {i : I} (outside : i ∉ used) : (∑ v, limited i v) = 1 := by
    have constraint (v : Bool) (j : J) (he : select j = i) : v = b j :=
      (outside (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, he⟩)).elim
    have unit (v : Bool) : limited i v = (2 : ℝ)⁻¹ := ite_eq_left (constraint v)
    simp only [unit, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
    norm_num
  calc
    _ = ∑ c : I → Bool, ∏ i, limited i (c i) := by
      apply Finset.sum_congr rfl
      intro c _
      have constraints : (∀ i j, select j = i → c i = b j) ↔
          (fun j => c (select j)) = b := by
        constructor
        · intro h
          funext j
          exact h _ _ rfl
        · intro h i j he
          rw [← he]
          exact congrFun h j
      unfold limited
      rw [Fintype.prod_ite_zero]
      by_cases meet : (fun j => c (select j)) = b
      · rw [ite_eq_left meet, ite_eq_left (constraints.mpr meet)]
      · rw [ite_eq_right meet, ite_eq_right (mt constraints.mp meet)]
    _ = ∏ i, ∑ v, limited i v := (Fintype.prod_sum limited).symm
    _ = ∏ i ∈ used, ∑ v, limited i v :=
      (Finset.prod_subset (Finset.subset_univ used) (fun _ _ h => limited_unused h)).symm
    _ = ∏ j : J, ∑ v, limited (select j) v := by
      unfold used
      exact Finset.prod_image (fun _ _ _ _ same => select.injective same)
    _ = _ := Finset.prod_congr rfl (fun x _ => limited_used x)

variable {Action : Type*} [Fintype Action] [DecidableEq Action] {n : Nat}

/-- The action weights and the selected report roots form the law used by
the finite influence-function calculation. -/
theorem action_and_selected_bits_mass (select : Fin (n + 1) ↪ I) (p : Action → ℝ)
    (a : Action) (b : Bits n) :
    (∑ u : Action × (I → Bool), if u.1 = a ∧ (fun j => u.2 (select j)) = b then
      p u.1 * ∏ _ : I, (2 : ℝ)⁻¹ else 0) =
      experimentMass p (a, b) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp only [experimentMass, true_and, uniformWeight_product]
    rw [← selected_bits_mass select b, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : (fun j => c (select j)) = b <;> simp [h]
  · intro x _ hx
    simp [hx]
  · simp

/-- Integrate a function of a pushed-forward finite observation. -/
theorem sum_pushforward {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (read : X → Y) (fine : X → ℝ) (coarse : Y → ℝ)
    (mass : ∀ j, (∑ i, if read i = j then fine i else 0) = coarse j) (f : Y → ℝ) :
    (∑ i, fine i * f (read i)) = ∑ j, coarse j * f j := by
  calc
    _ = ∑ i, ∑ j, if read i = j then fine i * f j else 0 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = ∑ j, ∑ i, if read i = j then fine i * f j else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← mass j, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : read i = j <;> simp [h]

open NPAdjustment.JointFiniteProxy in
/-- The finite adjustment variance can be computed after pushing forward the
state to the covariate, outcome, and actual treatment information used. -/
theorem adjustmentVariance_pushforward {X Y Z : Type*}
    [Fintype X] [Fintype Y] [DecidableEq Y] [DecidableEq Z]
    (read : X → Y) (fine : X → ℝ) (coarse : Y → ℝ)
    (mass : ∀ j, (∑ i, if read i = j then fine i else 0) = coarse j)
    (act : Y → Action) (z : Y → Z) (coeff : Action → ℝ) (outcome : Y → ℝ) :
    adjustmentVariance fine (act ∘ read) (z ∘ read) coeff (outcome ∘ read) =
      adjustmentVariance coarse act z coeff outcome := by
  have cell (a : Action) (s : Z) :
      cellMass fine (act ∘ read) (z ∘ read) a s = cellMass coarse act z a s := by
    unfold cellMass
    simpa only [Function.comp_apply, mul_ite, mul_zero, mul_one] using
      sum_pushforward read fine coarse mass (fun j => if act j = a ∧ z j = s then 1 else 0)
  have prop (a : Action) (s : Z) :
      propensity fine (act ∘ read) (z ∘ read) a s = propensity coarse act z a s := by
    unfold propensity
    rw [cell]
    congr 1
    simpa only [Function.comp_apply, mul_ite, mul_zero, mul_one] using
      sum_pushforward read fine coarse mass (fun j => if z j = s then 1 else 0)
  have reg (a : Action) (s : Z) :
      regression fine (act ∘ read) (z ∘ read) (outcome ∘ read) a s =
        regression coarse act z outcome a s := by
    unfold regression
    rw [cell]
    congr 1
    simpa only [Function.comp_apply, mul_ite, mul_zero] using
      sum_pushforward read fine coarse mass
        (fun j => if act j = a ∧ z j = s then outcome j else 0)
  have center (a : Action) :
      meanFromRegression fine (act ∘ read) (z ∘ read) (outcome ∘ read) a =
        meanFromRegression coarse act z outcome a := by
    unfold meanFromRegression
    simp only [reg, Function.comp_apply]
    exact sum_pushforward read fine coarse mass (fun j => regression coarse act z outcome a (z j))
  have score (i : X) :
      adjustmentScore fine (act ∘ read) (z ∘ read) coeff (outcome ∘ read) i =
        adjustmentScore coarse act z coeff outcome (read i) := by
    simp only [adjustmentScore, reg, prop, center, Function.comp_apply]
  simp only [adjustmentVariance, score]
  rw [sum_pushforward read fine coarse mass
      (fun j => adjustmentScore coarse act z coeff outcome j ^ 2),
    sum_pushforward read fine coarse mass (adjustmentScore coarse act z coeff outcome)]

end NPAdjustment.JointParity

#print axioms NPAdjustment.JointParity.selected_bits_mass
#print axioms NPAdjustment.JointParity.action_and_selected_bits_mass
#print axioms NPAdjustment.JointParity.adjustmentVariance_pushforward
