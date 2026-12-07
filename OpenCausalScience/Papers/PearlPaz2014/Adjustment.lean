module
public import OpenCausalScience.Probability.ConditionalIndependence
public import OpenCausalScience.Probability.FiniteSummation

/-! # Adjustment estimands and c-equivalence

Pearl and Paz, "Confounding equivalence in causal inference",
J. Causal Inference 2(1):75–93 (2014), <https://doi.org/10.1515/jci-2013-0020>.
Checked against UCLA Technical Report R-343w ("Revised and submitted",
October 2013), <https://ftp.cs.ucla.edu/pub/stat_ser/r343w.pdf>.

* Equation (1) (p. 2): `A(x, y, Z) = Σ_z P(y | x, z) P(z)` (`adjustment`).
* Definition 1 (p. 2): `T ∼ Z` when `A(x, y, T) = A(x, y, Z)` for all `x, y`
  (`CEquivalent`, in one distribution).
* Theorem 1 (p. 5): `(X ⊥ Z | T)` and `(Y ⊥ T | X, Z)` give `T ∼ Z`
  (`adjustment_eq_of_independent`).
* Corollary 1 (p. 6): either `C*` or `C**` gives `T ∼ Z`
  (`c_equivalent_of_corollary`).
* Lemma 2 (p. 7): a set is c-equivalent to each of its Markov blankets,
  read statistically as `X ⊥ S | S'` for a subvector `S'` of `S`
  (`adjustment_eq_of_blanket`).
* Theorem 2 (p. 7), sufficiency of condition 1 in statistical form:
  `X ⊥ (Z, T) | S_I` with `S_I` determined by both `Z` and `T` gives
  `Z ∼ T` (`c_equivalent_of_common`). The proof is the chain
  `Z ∼ S_I ∼ T` of Lemma 2.
* Theorem 4 (p. 13): `S₁ ⊥ X | T` and `S₂ ⊥ Y | S₁, X, T` give
  `T ∼ T ∪ S₁ ∪ S₂` (`c_equivalent_of_set_subset`).

Covariate sets are observables `Ω → Z` of a finite rational distribution;
the sum in Equation (1) runs over the values the covariates take on the
atoms. The paper divides by `P(x, t)`. The theorems assume the needed
positivity as `Overlap`: every treatment value with positive probability has
positive probability in every stratum of positive probability. Strictly
positive distributions satisfy it. Rational division by zero returns zero,
so empty cells contribute zero.
-/

namespace OpenCausalScience.Papers.PearlPaz2014.Adjustment

open OpenCausalScience.Probability
open FiniteLaw
open FiniteSummation

@[expose] public section

variable {Ω A B T Z I S : Type}
variable [DecidableEq A] [DecidableEq B] [DecidableEq T] [DecidableEq Z] [DecidableEq I]
  [DecidableEq S]

local infixr:60 " ∩ₑ " => andEvent

/-- The values that an observable takes on the atoms, without repetition. -/
def support (law : FiniteLaw Ω) (z : Ω → Z) : List Z := distinctValues (law.atoms.map z)

/-- Equation (1) at `X = a`, `Y = b`: `Σ_c P(Y = b | X = a, Z = c) P(Z = c)`. -/
def adjustment (law : FiniteLaw Ω) (x : Ω → A) (y : Ω → B) (z : Ω → Z) (a : A) (b : B) : Rat :=
  sumOver (support law z) fun c =>
    law.mass (valueEvent z c ∩ₑ valueEvent x a ∩ₑ valueEvent y b) * law.mass (valueEvent z c) /
      law.mass (valueEvent z c ∩ₑ valueEvent x a)

/-- Definition 1 in one distribution. -/
def CEquivalent (law : FiniteLaw Ω) (x : Ω → A) (y : Ω → B) (t : Ω → T) (z : Ω → Z) : Prop :=
  ∀ a b, adjustment law x y t a b = adjustment law x y z a b

/-- Positivity used by the adjustment estimand of `t`. -/
def Overlap (law : FiniteLaw Ω) (x : Ω → A) (t : Ω → T) : Prop :=
  ∀ a c, law.mass (valueEvent x a) ≠ 0 → law.mass (valueEvent t c) ≠ 0 →
    law.mass (valueEvent t c ∩ₑ valueEvent x a) ≠ 0

private theorem mass_congr (law : FiniteLaw Ω) {e f : Ω → Bool} (h : ∀ ω, e ω = f ω) :
    law.mass e = law.mass f :=
  congrArg law.mass (funext h)

private theorem zero_of_le_zero (law : FiniteLaw Ω) {sub event : Ω → Bool}
    (h : ∀ ω, sub ω = true → event ω = true) (zero : law.mass event = 0) : law.mass sub = 0 :=
  Rat.le_antisymm (zero ▸ law.mass_mono fun ω _ hω => h ω hω) (law.mass_nonnegative _)

private theorem sum_zero {α : Type} (values : List α) : sumOver values (fun _ => (0 : Rat)) = 0 := by
  induction values with
  | nil => rfl
  | cons _ rest ih =>
    change 0 + sumOver rest (fun _ => (0 : Rat)) = 0
    rw [ih, Rat.add_zero]

private theorem div_zero' (p : Rat) : p / 0 = 0 := by
  rw [Rat.div_def, Rat.inv_zero, Rat.mul_zero]

private theorem zero_div' (p : Rat) : 0 / p = 0 := by
  rw [Rat.div_def, Rat.zero_mul]

private theorem mass_false (law : FiniteLaw Ω) : law.mass (fun _ => false) = 0 := by
  unfold FiniteLaw.mass FiniteMass.mass
  generalize law.atoms = atoms
  induction atoms with
  | nil => rfl
  | cons _ rest ih =>
    simp only [List.map_cons, List.sum_cons, Bool.false_eq_true, ↓reduceIte, Rat.zero_add]
    exact ih

/-- Summing a stratum over the values of `t` returns the stratum. -/
private theorem marginal (law : FiniteLaw Ω) (t : Ω → T) (event : Ω → Bool) :
    sumOver (support law t) (fun c => law.mass (valueEvent t c ∩ₑ event)) = law.mass event := by
  rw [← law.event_value_sum t event]
  unfold sumOver support
  congr 1
  apply List.map_congr_left
  intro c _
  rw [and_event_comm]

/-- Theorem 1: `(X ⊥ Z | T)` and `(Y ⊥ T | X, Z)` give `A(x, y, T) = A(x, y, Z)`. -/
theorem adjustment_eq_of_independent (law : FiniteLaw Ω) (x : Ω → A) (y : Ω → B) (t : Ω → T)
    (z : Ω → Z) (first : law.IndependentGiven x z t)
    (second : law.IndependentGiven y t (fun ω => (x ω, z ω)))
    (overlap : Overlap law x t) (a : A) (b : B) :
    adjustment law x y t a b = adjustment law x y z a b := by
  let r : Z → Rat := fun d =>
    law.mass (valueEvent z d ∩ₑ valueEvent x a ∩ₑ valueEvent y b) /
      law.mass (valueEvent z d ∩ₑ valueEvent x a)
  have term (c : T) :
      law.mass (valueEvent t c ∩ₑ valueEvent x a ∩ₑ valueEvent y b) * law.mass (valueEvent t c) /
          law.mass (valueEvent t c ∩ₑ valueEvent x a) =
        sumOver (support law z) (fun d => r d * law.mass (valueEvent t c ∩ₑ valueEvent z d)) := by
    by_cases hx : law.mass (valueEvent x a) = 0
    · have cell : law.mass (valueEvent t c ∩ₑ valueEvent x a ∩ₑ valueEvent y b) = 0 :=
        zero_of_le_zero law (fun ω h => by
          simp only [andEvent, Bool.and_eq_true] at h
          exact h.2.1) hx
      have ratio (d : Z) : r d = 0 := by
        have numerator : law.mass (valueEvent z d ∩ₑ valueEvent x a ∩ₑ valueEvent y b) = 0 :=
          zero_of_le_zero law (fun ω h => by
            simp only [andEvent, Bool.and_eq_true] at h
            exact h.2.1) hx
        simp only [r, numerator, zero_div']
      rw [cell, Rat.zero_mul, zero_div']
      simp only [ratio, Rat.zero_mul]
      exact (sum_zero _).symm
    by_cases hc : law.mass (valueEvent t c) = 0
    · have cells (d : Z) : law.mass (valueEvent t c ∩ₑ valueEvent z d) = 0 :=
        zero_of_le_zero law (fun ω h => by
          simp only [andEvent, Bool.and_eq_true] at h
          exact h.1) hc
      rw [hc, Rat.mul_zero, zero_div']
      simp only [cells, Rat.mul_zero]
      exact (sum_zero _).symm
    have hca := overlap a c hx hc
    have expand := (law.event_value_sum z
      (valueEvent t c ∩ₑ valueEvent x a ∩ₑ valueEvent y b)).symm
    change _ = sumOver (support law z) _ at expand
    rw [expand]
    have scale (s : Rat) : s * law.mass (valueEvent t c) / law.mass (valueEvent t c ∩ₑ valueEvent x a) =
        s * (law.mass (valueEvent t c) / law.mass (valueEvent t c ∩ₑ valueEvent x a)) := by
      rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
    rw [scale, ← sum_mul_right]
    apply sum_congr
    intro d _
    have ii := second (a, d) (fun v => decide (v = b)) (fun v => decide (v = c))
    have i := first c (fun v => decide (v = a)) (fun v => decide (v = d))
    rw [mass_congr law (e := valueEvent (fun ω => (x ω, z ω)) (a, d) ∩ₑ
        ((fun v => decide (v = b)) ∘ y) ∩ₑ ((fun v => decide (v = c)) ∘ t))
        (f := (valueEvent t c ∩ₑ valueEvent x a ∩ₑ valueEvent y b) ∩ₑ valueEvent z d)
        (fun ω => by
          simp only [andEvent, valueEvent, Function.comp_apply, Prod.mk.injEq, Bool.decide_and]
          ac_rfl),
      mass_congr law (e := valueEvent (fun ω => (x ω, z ω)) (a, d))
        (f := valueEvent z d ∩ₑ valueEvent x a)
        (fun ω => by
          simp only [andEvent, valueEvent, Prod.mk.injEq, Bool.decide_and]
          ac_rfl),
      mass_congr law (e := valueEvent (fun ω => (x ω, z ω)) (a, d) ∩ₑ
        ((fun v => decide (v = b)) ∘ y))
        (f := valueEvent z d ∩ₑ valueEvent x a ∩ₑ valueEvent y b)
        (fun ω => by
          simp only [andEvent, valueEvent, Function.comp_apply, Prod.mk.injEq, Bool.decide_and]
          ac_rfl),
      mass_congr law (e := valueEvent (fun ω => (x ω, z ω)) (a, d) ∩ₑ
        ((fun v => decide (v = c)) ∘ t))
        (f := valueEvent t c ∩ₑ valueEvent x a ∩ₑ valueEvent z d)
        (fun ω => by
          simp only [andEvent, valueEvent, Function.comp_apply, Prod.mk.injEq, Bool.decide_and]
          ac_rfl)] at ii
    rw [mass_congr law (e := valueEvent t c ∩ₑ ((fun v => decide (v = a)) ∘ x) ∩ₑ
        ((fun v => decide (v = d)) ∘ z))
        (f := valueEvent t c ∩ₑ valueEvent x a ∩ₑ valueEvent z d)
        (fun _ => rfl),
      mass_congr law (e := valueEvent t c ∩ₑ ((fun v => decide (v = a)) ∘ x))
        (f := valueEvent t c ∩ₑ valueEvent x a) (fun _ => rfl),
      mass_congr law (e := valueEvent t c ∩ₑ ((fun v => decide (v = d)) ∘ z))
        (f := valueEvent t c ∩ₑ valueEvent z d) (fun _ => rfl)] at i
    by_cases hda : law.mass (valueEvent z d ∩ₑ valueEvent x a) = 0
    · have cell : law.mass ((valueEvent t c ∩ₑ valueEvent x a ∩ₑ valueEvent y b) ∩ₑ
          valueEvent z d) = 0 :=
        zero_of_le_zero law (fun ω h => by
          simp only [andEvent, Bool.and_eq_true] at h ⊢
          exact ⟨h.2, h.1.2.1⟩) hda
      simp only [r, cell, hda, div_zero', Rat.zero_mul]
    · simp only [r]
      generalize law.mass ((valueEvent t c ∩ₑ valueEvent x a ∩ₑ valueEvent y b) ∩ₑ
        valueEvent z d) = q at *
      generalize law.mass (valueEvent z d ∩ₑ valueEvent x a) = m₁ at *
      generalize law.mass (valueEvent z d ∩ₑ valueEvent x a ∩ₑ valueEvent y b) = m₂ at *
      generalize law.mass (valueEvent t c ∩ₑ valueEvent x a ∩ₑ valueEvent z d) = m₃ at *
      generalize law.mass (valueEvent t c ∩ₑ valueEvent x a) = m₄ at *
      generalize law.mass (valueEvent t c ∩ₑ valueEvent z d) = m₅ at *
      generalize law.mass (valueEvent t c) = m₆ at *
      grind
  unfold adjustment
  rw [sum_congr _ _ _ (fun c _ => term c), sum_swap]
  apply sum_congr
  intro d _
  rw [sum_mul_left, marginal law t (valueEvent z d)]
  simp only [r]
  grind

/-- Corollary 1: either `C*` or `C**` gives `T ∼ Z`. -/
theorem c_equivalent_of_corollary (law : FiniteLaw Ω) (x : Ω → A) (y : Ω → B) (t : Ω → T)
    (z : Ω → Z)
    (conditions :
      (law.IndependentGiven x z t ∧ law.IndependentGiven y t (fun ω => (x ω, z ω)) ∧
          Overlap law x t) ∨
        (law.IndependentGiven x t z ∧ law.IndependentGiven y z (fun ω => (x ω, t ω)) ∧
          Overlap law x z)) :
    CEquivalent law x y t z := by
  intro a b
  rcases conditions with ⟨first, second, overlap⟩ | ⟨first, second, overlap⟩
  · exact adjustment_eq_of_independent law x y t z first second overlap a b
  · exact (adjustment_eq_of_independent law x y z t first second overlap a b).symm

omit [DecidableEq B] in
/-- An observable determined by the conditioning observable is independent of
everything given it. -/
theorem independent_of_determined {C D : Type} [DecidableEq C] (law : FiniteLaw Ω)
    (y : Ω → B) (r : Ω → D) (c : Ω → C) (g : C → D) (determined : ∀ ω, r ω = g (c ω)) :
    law.IndependentGiven y r c := by
  intro v f h
  by_cases keep : h (g v) = true
  · have same : valueEvent c v ∩ₑ (h ∘ r) = valueEvent c v := by
      funext ω
      by_cases hω : c ω = v
      · simp [andEvent, valueEvent, hω, determined ω, keep]
      · simp [andEvent, valueEvent, hω]
    have sameY : valueEvent c v ∩ₑ (f ∘ y) ∩ₑ (h ∘ r) = valueEvent c v ∩ₑ (f ∘ y) := by
      funext ω
      by_cases hω : c ω = v
      · simp [andEvent, valueEvent, hω, determined ω, keep]
      · simp [andEvent, valueEvent, hω]
    rw [sameY, same]
  · have empty : valueEvent c v ∩ₑ (h ∘ r) = fun _ => false := by
      funext ω
      by_cases hω : c ω = v
      · simp [andEvent, valueEvent, hω, determined ω, keep]
      · simp [andEvent, valueEvent, hω]
    have emptyY : valueEvent c v ∩ₑ (f ∘ y) ∩ₑ (h ∘ r) = fun _ => false := by
      funext ω
      by_cases hω : c ω = v
      · simp [andEvent, valueEvent, hω, determined ω, keep]
      · simp [andEvent, valueEvent, hω]
    rw [empty, emptyY, mass_false, Rat.zero_mul, Rat.mul_zero]

/-- Lemma 2: if `S'` is a function of `S` and `X ⊥ S | S'`, then `S ∼ S'`. -/
theorem adjustment_eq_of_blanket (law : FiniteLaw Ω) (x : Ω → A) (y : Ω → B) (s : Ω → S)
    (s' : Ω → I) (restrict : S → I) (determined : ∀ ω, s' ω = restrict (s ω))
    (blanket : law.IndependentGiven x s s') (overlap : Overlap law x s') (a : A) (b : B) :
    adjustment law x y s a b = adjustment law x y s' a b :=
  (adjustment_eq_of_independent law x y s' s blanket
    (independent_of_determined law y s' (fun ω => (x ω, s ω)) (fun p => restrict p.2)
      determined)
    overlap a b).symm

/-- Theorem 2, condition 1, in statistical form: if `S_I` is determined by
both `Z` and `T` and `X ⊥ (Z, T) | S_I`, then `Z ∼ T`. -/
theorem c_equivalent_of_common (law : FiniteLaw Ω) (x : Ω → A) (y : Ω → B) (z : Ω → Z)
    (t : Ω → T) (common : Ω → I) (fromZ : Z → I) (fromT : T → I)
    (hz : ∀ ω, common ω = fromZ (z ω)) (ht : ∀ ω, common ω = fromT (t ω))
    (separated : law.IndependentGiven x (fun ω => (z ω, t ω)) common)
    (overlap : Overlap law x common) :
    CEquivalent law x y z t := by
  intro a b
  rw [adjustment_eq_of_blanket law x y z common fromZ hz (separated.map_right Prod.fst) overlap,
    adjustment_eq_of_blanket law x y t common fromT ht (separated.map_right Prod.snd) overlap]

/-- Theorem 4 (set–subset equivalence): `S₁ ⊥ X | T` and `S₂ ⊥ Y | S₁, X, T`
give `T ∼ (T, S₁, S₂)`. -/
theorem c_equivalent_of_set_subset {S₁ S₂ : Type} [DecidableEq S₁] [DecidableEq S₂]
    (law : FiniteLaw Ω) (x : Ω → A) (y : Ω → B) (t : Ω → T) (s₁ : Ω → S₁) (s₂ : Ω → S₂)
    (first : law.IndependentGiven x s₁ t)
    (second : law.IndependentGiven y s₂ (fun ω => (x ω, (t ω, s₁ ω))))
    (overlapT : Overlap law x t) (overlapAll : Overlap law x (fun ω => (t ω, s₁ ω, s₂ ω))) :
    CEquivalent law x y t (fun ω => (t ω, s₁ ω, s₂ ω)) := by
  intro a b
  have pairFirst : law.IndependentGiven x (fun ω => (t ω, s₁ ω)) t :=
    ((independent_given_pair_condition_left_iff.mpr first.symm).symm).map_right Prod.swap
  have step₁ := adjustment_eq_of_independent law x y t (fun ω => (t ω, s₁ ω)) pairFirst
    (independent_of_determined law y t _ (fun p => p.2.1) (fun _ => rfl)) overlapT a b
  have tripleSecond : law.IndependentGiven y (fun ω => (t ω, s₁ ω, s₂ ω))
      (fun ω => (x ω, (t ω, s₁ ω))) := by
    have paired := (independent_given_pair_condition_left_iff.mpr second.symm).symm
    exact paired.map_right fun p => (p.2.2.1, p.2.2.2, p.1)
  have step₂ := adjustment_eq_of_independent law x y (fun ω => (t ω, s₁ ω, s₂ ω))
    (fun ω => (t ω, s₁ ω))
    (independent_of_determined law x _ _ (fun p => (p.1, p.2.1)) (fun _ => rfl))
    tripleSecond overlapAll a b
  rw [step₁, ← step₂]

end

end OpenCausalScience.Papers.PearlPaz2014.Adjustment
