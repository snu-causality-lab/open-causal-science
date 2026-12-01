module
public import OpenCausalScience.Papers.KarlssonEtAl2026.PseudoRisk

/-! # Efficiency comparison for time-independent adjustment

Rotnitzky and Smucler, JMLR 21(188), 2020, Lemmas 4–5 and Theorem 6.
<https://jmlr.org/papers/v21/19-1026.html>
-/

namespace OpenCausalScience.Papers.RotnitzkySmucler2020.EfficientAdjustment

@[expose] public section

open OpenCausalScience.Probability FiniteLaw FiniteSummation
open OpenCausalScience.Papers.KarlssonEtAl2026.PseudoRisk

local infixr:60 " ∩ₑ " => andEvent

variable {Ω A B G Z : Type}

def eventMoment (law : FiniteLaw Ω) (e : Ω → Bool) (f : Ω → Rat) : Rat :=
  FiniteMass.mass law.atoms (fun u => law.weight u * f u) e

/-- Conditional expectation on an event. The supported strata below have positive mass. -/
def eventMean (law : FiniteLaw Ω) (e : Ω → Bool) (f : Ω → Rat) : Rat :=
  eventMoment law e f / law.mass e

private theorem eventMoment_congr (law : FiniteLaw Ω) (e : Ω → Bool) (f g : Ω → Rat)
    (h : ∀ u ∈ law.atoms, e u = true → f u = g u) :
    eventMoment law e f = eventMoment law e g := by
  unfold eventMoment FiniteMass.mass
  apply sum_congr
  intro u hu
  cases he : e u
  · simp
  · simp [h u hu he]

private theorem eventMoment_mul_const (law : FiniteLaw Ω) (e : Ω → Bool)
    (f : Ω → Rat) (r : Rat) :
    eventMoment law e (fun u => f u * r) = eventMoment law e f * r := by
  unfold eventMoment FiniteMass.mass
  change sumOver _ _ = sumOver _ _ * _
  rw [← sum_mul_right]
  apply sum_congr
  intro u _
  cases e u <;> simp [Rat.zero_mul, Rat.mul_assoc]

private theorem eventMoment_add (law : FiniteLaw Ω) (e : Ω → Bool) (f g : Ω → Rat) :
    eventMoment law e (fun u => f u + g u) = eventMoment law e f + eventMoment law e g := by
  unfold eventMoment FiniteMass.mass
  induction law.atoms with
  | nil => simp [Rat.zero_add]
  | cons u rest ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    cases e u <;> simp [Rat.zero_add, Rat.mul_add] <;> grind

private theorem eventMoment_const (law : FiniteLaw Ω) (e : Ω → Bool) (r : Rat) :
    eventMoment law e (fun _ => r) = law.mass e * r := by
  unfold eventMoment FiniteLaw.mass FiniteMass.mass
  change sumOver _ _ = sumOver _ _ * _
  rw [← sum_mul_right]
  apply sum_congr
  intro u _
  cases e u <;> simp [Rat.zero_mul]

private theorem eventMoment_sub (law : FiniteLaw Ω) (e : Ω → Bool) (f g : Ω → Rat) :
    eventMoment law e (fun u => f u - g u) = eventMoment law e f - eventMoment law e g := by
  have h : (fun u => f u - g u) = (fun u => f u + g u * (-1)) := by
    funext u
    grind
  rw [h, eventMoment_add, eventMoment_mul_const]
  grind

private theorem eventMoment_indicator (law : FiniteLaw Ω) (e p : Ω → Bool) :
    eventMoment law e (fun u => if p u then 1 else 0) = law.mass (e ∩ₑ p) := by
  unfold eventMoment FiniteLaw.mass FiniteMass.mass
  apply sum_congr
  intro u _
  cases he : e u <;> cases hp : p u <;> simp [andEvent, he, hp, Rat.mul_zero, Rat.mul_one]

private theorem eventMoment_one (law : FiniteLaw Ω) (f : Ω → Rat) :
    eventMoment law (fun _ => true) f = expectation law f := by
  simp [eventMoment, FiniteMass.mass_univ, expectation, sumOver]

private def values [DecidableEq Z] (law : FiniteLaw Ω) (z : Ω → Z) : List Z :=
  distinctValues (law.atoms.map z)

private theorem eventMoment_partition [DecidableEq Z] (law : FiniteLaw Ω)
    (e : Ω → Bool) (z : Ω → Z) (f : Ω → Rat) :
    sumOver (values law z) (fun c => eventMoment law (e ∩ₑ valueEvent z c) f) =
      eventMoment law e f :=
  FiniteMass.sum_masses_of_partition _ (nodup_distinctValues _) _ _ z
    (fun _u hu => (mem_distinctValues _ _).2 (List.mem_map_of_mem hu)) e

private theorem eventMoment_mul_observable [DecidableEq Z] (law : FiniteLaw Ω)
    (e : Ω → Bool) (z : Ω → Z) (f : Ω → Rat) (k : Z → Rat) :
    eventMoment law e (fun u => f u * k (z u)) =
      sumOver (values law z) (fun c => eventMoment law (e ∩ₑ valueEvent z c) f * k c) := by
  rw [← eventMoment_partition law e z (fun u => f u * k (z u))]
  apply sum_congr
  intro c _
  rw [← eventMoment_mul_const]
  apply eventMoment_congr
  intro u _ hu
  have hz : z u = c := of_decide_eq_true (Bool.and_eq_true_iff.mp hu).2
  rw [hz]

private theorem eventMoment_comp [DecidableEq Z] (law : FiniteLaw Ω)
    (e : Ω → Bool) (z : Ω → Z) (k : Z → Rat) :
    eventMoment law e (k ∘ z) =
      sumOver (values law z) (fun c => law.mass (e ∩ₑ valueEvent z c) * k c) := by
  simpa only [Function.comp_def, Rat.one_mul, eventMoment_const, Rat.mul_one] using
    eventMoment_mul_observable law e z (fun _ => 1) k

private theorem eventMoment_of_independent [DecidableEq A] [DecidableEq Z]
    (law : FiniteLaw Ω) (e : Ω → Bool) (x : Ω → A) (z : Ω → Z)
    (h : law.IndependentAt x z e) (q : Z → Bool) (f : A → Rat) :
    eventMoment law (e ∩ₑ (q ∘ z)) (f ∘ x) * law.mass e =
      eventMoment law e (f ∘ x) * law.mass (e ∩ₑ (q ∘ z)) := by
  rw [eventMoment_comp, eventMoment_comp, ← sum_mul_right, ← sum_mul_right]
  apply sum_congr
  intro a _
  have eq := h (fun b => decide (b = a)) q
  change law.mass (e ∩ₑ valueEvent x a ∩ₑ (q ∘ z)) * law.mass e =
    law.mass (e ∩ₑ valueEvent x a) * law.mass (e ∩ₑ (q ∘ z)) at eq
  rw [and_event_assoc, and_event_comm (q ∘ z) (valueEvent x a)]
  grind

private theorem eventMean_of_independent [DecidableEq A] [DecidableEq Z]
    (law : FiniteLaw Ω) (e : Ω → Bool) (x : Ω → A) (z : Ω → Z)
    (h : law.IndependentAt x z e) (q : Z → Bool) (f : A → Rat)
    (supported : law.mass (e ∩ₑ (q ∘ z)) ≠ 0) :
    eventMean law (e ∩ₑ (q ∘ z)) (f ∘ x) = eventMean law e (f ∘ x) := by
  have pos := law.mass_nonnegative (e ∩ₑ (q ∘ z))
  have le : law.mass (e ∩ₑ (q ∘ z)) ≤ law.mass e := by
    apply law.mass_mono
    exact fun u _ hu => (Bool.and_eq_true_iff.mp hu).1
  have coarse : law.mass e ≠ 0 := by grind
  unfold eventMean
  have eq := eventMoment_of_independent law e x z h q f
  have scaled := congrArg (fun t : Rat => t / law.mass e / law.mass (e ∩ₑ (q ∘ z))) eq
  rw [Rat.mul_div_cancel coarse] at scaled
  simp only [Rat.div_def] at scaled ⊢
  have fineCancel := Rat.mul_inv_cancel _ supported
  grind

private theorem residual_moment (law : FiniteLaw Ω) (e : Ω → Bool) (f : Ω → Rat)
    (supported : law.mass e ≠ 0) :
    eventMoment law e (fun u => f u - eventMean law e f) = 0 := by
  rw [eventMoment_sub, eventMoment_const, Rat.mul_comm, eventMean,
    Rat.div_mul_cancel supported, Rat.sub_self]

private theorem expectation_mul_eq_zero_of_cell_zero [DecidableEq Z]
    (law : FiniteLaw Ω) (z : Ω → Z) (f : Ω → Rat) (k : Z → Rat)
    (h : ∀ c ∈ values law z, eventMoment law (valueEvent z c) f = 0) :
    expectation law (fun u => f u * k (z u)) = 0 := by
  rw [← eventMoment_one, eventMoment_mul_observable]
  have eq (c : Z) (hc : c ∈ values law z) :
      eventMoment law ((fun _ => true) ∩ₑ valueEvent z c) f * k c = 0 := by
    have ev : (fun _ : Ω => true) ∩ₑ valueEvent z c = valueEvent z c := by
      funext u
      simp [andEvent]
    rw [ev, h c hc, Rat.zero_mul]
  rw [sum_congr _ _ _ eq]
  induction values law z with
  | nil => rfl
  | cons c tail ih => simpa only [sumOver, List.map_cons, List.sum_cons, Rat.zero_add] using ih

private theorem eventMoment_zero (law : FiniteLaw Ω) (e : Ω → Bool) :
    eventMoment law e (fun _ => 0) = 0 := by
  rw [eventMoment_const, Rat.mul_zero]

private theorem eventMoment_eq_zero_of_false (law : FiniteLaw Ω) (e : Ω → Bool)
    (f : Ω → Rat) (h : ∀ u ∈ law.atoms, e u = false) : eventMoment law e f = 0 := by
  rw [← eventMoment_zero law e]
  apply eventMoment_congr
  intro u hu he
  simp [h u hu] at he

private theorem mass_ne_zero_of_sub_mass (law : FiniteLaw Ω) {e d : Ω → Bool}
    (h : ∀ u ∈ law.atoms, e u = true → d u = true) (fine : law.mass e ≠ 0) :
    law.mass d ≠ 0 := fun hd => fine (law.submass_eq_zero h hd)

private theorem value_event_pair_eq [DecidableEq A] [DecidableEq Z] (x : Ω → A) (z : Ω → Z)
    (a : A) (c : Z) : valueEvent (fun u => (x u, z u)) (a, c) = valueEvent x a ∩ₑ valueEvent z c :=
  value_event_pair x z a c

private theorem eventMoment_sum (law : FiniteLaw Ω) (e : Ω → Bool)
    (levels : List Z) (f : Z → Ω → Rat) :
    eventMoment law e (fun u => sumOver levels (fun c => f c u)) =
      sumOver levels (fun c => eventMoment law e (f c)) := by
  induction levels with
  | nil => exact eventMoment_zero law e
  | cons c tail ih =>
    change eventMoment law e (fun u => f c u + sumOver tail (fun k => f k u)) =
      eventMoment law e (f c) + sumOver tail (fun k => eventMoment law e (f k))
    rw [eventMoment_add, ih]

private theorem sumOver_zero (levels : List A) : sumOver levels (fun _ => 0) = 0 := by
  induction levels with
  | nil => rfl
  | cons c tail ih => change 0 + sumOver tail (fun _ => 0) = 0; rw [Rat.zero_add, ih]

private theorem sumOver_add (levels : List A) (f g : A → Rat) :
    sumOver levels (fun c => f c + g c) = sumOver levels f + sumOver levels g := by
  induction levels with
  | nil => exact (Rat.zero_add (a := 0)).symm
  | cons c tail ih =>
    change f c + g c + sumOver tail (fun k => f k + g k) =
      (f c + sumOver tail f) + (g c + sumOver tail g)
    rw [ih]
    grind

private theorem variance_add_of_orthogonal (law : FiniteLaw Ω) (f r : Ω → Rat)
    (mean : expectation law r = 0) (cross : expectation law (fun u => f u * r u) = 0) :
    variance law (fun u => f u + r u) = variance law f + variance law r := by
  have center : expectation law (fun u => f u + r u) = expectation law f := by
    rw [expectation_add, mean, Rat.add_zero]
  have square : (fun u => (f u + r u - expectation law f) ^ 2) =
      (fun u => ((f u - expectation law f) ^ 2 + r u ^ 2) +
        (2 * (f u * r u) + (-2 * expectation law f) * r u)) := by
    funext u
    grind
  unfold variance
  rw [center, square, mean]
  simp only [Rat.sub_eq_add_neg, Rat.neg_zero, expectation_add, expectation_scale, mean, cross,
    Rat.mul_zero, Rat.add_zero]

private theorem variance_nonnegative (law : FiniteLaw Ω) (f : Ω → Rat) :
    0 ≤ variance law f := by
  have h : expectation law (fun _ => 0) = 0 := by
    rw [← eventMoment_one, eventMoment_zero]
  rw [← h]
  exact expectation_mono _ _ _ (fun u _ => sq_nonnegative _)

/-- The treatment propensity in a covariate cell. -/
def propensity [DecidableEq A] [DecidableEq Z] (law : FiniteLaw Ω)
    (treatment : Ω → A) (z : Ω → Z) (a : A) (c : Z) : Rat :=
  law.mass (valueEvent z c ∩ₑ valueEvent treatment a) / law.mass (valueEvent z c)

/-- The mean outcome within a treatment and covariate cell. -/
def outcomeRegression [DecidableEq A] [DecidableEq Z] (law : FiniteLaw Ω)
    (treatment : Ω → A) (outcome : Ω → Rat) (z : Ω → Z) (a : A) (c : Z) : Rat :=
  eventMean law (valueEvent z c ∩ₑ valueEvent treatment a) outcome

/-- Positivity for the listed treatment levels in every represented covariate stratum. -/
def Overlap [DecidableEq A] [DecidableEq Z] (law : FiniteLaw Ω)
    (treatment : Ω → A) (z : Ω → Z) (levels : List A) : Prop :=
  ∀ a ∈ levels, ∀ u ∈ law.atoms, law.mass (valueEvent z (z u) ∩ₑ valueEvent treatment a) ≠ 0

/-- The point-treatment adjustment influence score before subtracting its target mean. -/
def adjustmentScore [DecidableEq A] [DecidableEq Z] (law : FiniteLaw Ω)
    (treatment : Ω → A) (outcome : Ω → Rat) (z : Ω → Z) (a : A) (u : Ω) : Rat :=
  (if treatment u = a then 1 else 0) / propensity law treatment z a (z u) *
    (outcome u - outcomeRegression law treatment outcome z a (z u)) +
      outcomeRegression law treatment outcome z a (z u)

/-- The adjustment variance for a finite linear contrast of treatment-specific means. -/
def adjustmentVariance [DecidableEq A] [DecidableEq Z] (law : FiniteLaw Ω)
    (treatment : Ω → A) (outcome : Ω → Rat) (z : Ω → Z)
    (levels : List A) (coef : A → Rat) : Rat :=
  variance law (fun u => sumOver levels (fun a => coef a * adjustmentScore law treatment outcome z a u))

/-- The supplement in the score for a treatment level, denoted by `Qₐ` in Lemma 4. -/
def precisionIncrement [DecidableEq A] [DecidableEq B] [DecidableEq G] (law : FiniteLaw Ω)
    (treatment : Ω → A) (outcome : Ω → Rat) (b : Ω → B) (g : Ω → G) (a : A) (u : Ω) : Rat :=
  let z := fun v => (b v, g v)
  ((if treatment u = a then 1 else 0) / propensity law treatment z a (z u) - 1) *
    (outcomeRegression law treatment outcome z a (z u) -
      outcomeRegression law treatment outcome b a (b u))

private theorem propensity_pair_eq [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (law : FiniteLaw Ω) (treatment : Ω → A) (b : Ω → B) (g : Ω → G)
    (ci : law.IndependentGiven treatment g b) (a : A) (bc : B) (gc : G)
    (supported : law.mass (valueEvent (fun u => (b u, g u)) (bc, gc)) ≠ 0) :
    propensity law treatment (fun u => (b u, g u)) a (bc, gc) = propensity law treatment b a bc := by
  unfold propensity
  simp only [value_event_pair_eq]
  have eq := eventMean_of_independent law (valueEvent b bc) treatment g (ci bc)
    (fun c => decide (c = gc)) (fun c => if decide (c = a) then 1 else 0)
  change law.mass (valueEvent b bc ∩ₑ valueEvent g gc) ≠ 0 →
    eventMean law (valueEvent b bc ∩ₑ valueEvent g gc) (fun u => if valueEvent treatment a u then 1 else 0) =
      eventMean law (valueEvent b bc) (fun u => if valueEvent treatment a u then 1 else 0) at eq
  rw [value_event_pair_eq] at supported
  specialize eq supported
  simpa only [eventMean, eventMoment_indicator] using eq

private theorem supported_constituent [DecidableEq A] [DecidableEq Z] (law : FiniteLaw Ω)
    (treatment : Ω → A) (z : Ω → Z) (a : A) (c : Z)
    (positive : law.mass (valueEvent z c ∩ₑ valueEvent treatment a) ≠ 0) :
    law.mass (valueEvent z c) ≠ 0 :=
  mass_ne_zero_of_sub_mass law (fun _ _ hu => (Bool.and_eq_true_iff.mp hu).1) positive

private theorem propensity_ne_zero [DecidableEq A] [DecidableEq Z] (law : FiniteLaw Ω)
    (treatment : Ω → A) (z : Ω → Z) (a : A) (c : Z)
    (positive : law.mass (valueEvent z c ∩ₑ valueEvent treatment a) ≠ 0) :
    propensity law treatment z a c ≠ 0 := by
  unfold propensity
  intro hz
  have cancel := Rat.div_mul_cancel (a := law.mass (valueEvent z c ∩ₑ valueEvent treatment a))
    (supported_constituent law treatment z a c positive)
  rw [hz, Rat.zero_mul] at cancel
  exact positive cancel.symm

private theorem expectation_eq_zero_of_cell_zero [DecidableEq Z]
    (law : FiniteLaw Ω) (z : Ω → Z) (f : Ω → Rat)
    (h : ∀ c ∈ values law z, eventMoment law (valueEvent z c) f = 0) : expectation law f = 0 := by
  simpa only [Rat.mul_one] using expectation_mul_eq_zero_of_cell_zero law z f (fun _ => 1) h

private theorem mem_values [DecidableEq Z] (law : FiniteLaw Ω) (z : Ω → Z) (c : Z)
    (member : c ∈ values law z) : ∃ u ∈ law.atoms, z u = c :=
  List.mem_map.mp ((mem_distinctValues _ _).mp member)

private theorem precision_increment_cell_zero [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (law : FiniteLaw Ω) (treatment : Ω → A) (outcome : Ω → Rat) (b : Ω → B) (g : Ω → G)
    (a : A) (c : B × G)
    (positive : law.mass (valueEvent (fun u => (b u, g u)) c ∩ₑ valueEvent treatment a) ≠ 0) :
    eventMoment law (valueEvent (fun u => (b u, g u)) c)
      (precisionIncrement law treatment outcome b g a) = 0 := by
  let z := fun u => (b u, g u)
  let e := valueEvent z c
  let p := propensity law treatment z a c
  let d := outcomeRegression law treatment outcome z a c - outcomeRegression law treatment outcome b a c.1
  have h : eventMoment law e (precisionIncrement law treatment outcome b g a) =
      eventMoment law e (fun u => ((if valueEvent treatment a u then 1 else 0) / p - 1) * d) := by
    apply eventMoment_congr
    intro u _ hu
    have hz : z u = c := of_decide_eq_true hu
    have hb : b u = c.1 := congrArg Prod.fst hz
    simp only [precisionIncrement, p, d, valueEvent, decide_eq_true_eq]
    change ((if treatment u = a then 1 else 0) / propensity law treatment z a (z u) - 1) *
      (outcomeRegression law treatment outcome z a (z u) - outcomeRegression law treatment outcome b a (b u)) = _
    rw [hz, hb]
  change eventMoment law e _ = 0
  rw [h, eventMoment_mul_const, eventMoment_sub]
  simp only [Rat.div_def]
  rw [eventMoment_mul_const, eventMoment_indicator, eventMoment_const, Rat.mul_one]
  have he : law.mass e ≠ 0 := supported_constituent law treatment z a c positive
  have hp : p ≠ 0 := propensity_ne_zero law treatment z a c positive
  have hm : p * law.mass e = law.mass (e ∩ₑ valueEvent treatment a) := Rat.div_mul_cancel he
  have inv := Rat.mul_inv_cancel p hp
  grind

private def weightedResidual [DecidableEq A] [DecidableEq Z] (law : FiniteLaw Ω)
    (treatment : Ω → A) (outcome : Ω → Rat) (z : Ω → Z) (a : A) (u : Ω) : Rat :=
  (if treatment u = a then 1 else 0) / propensity law treatment z a (z u) *
    (outcome u - outcomeRegression law treatment outcome z a (z u))

private theorem weightedResidual_cell_zero [DecidableEq A] [DecidableEq Z] (law : FiniteLaw Ω)
    (treatment : Ω → A) (outcome : Ω → Rat) (z : Ω → Z) (a : A) (c : A × Z)
    (positive : law.mass (valueEvent z c.2 ∩ₑ valueEvent treatment a) ≠ 0) :
    eventMoment law (valueEvent (fun u => (treatment u, z u)) c)
      (weightedResidual law treatment outcome z a) = 0 := by
  rcases c with ⟨arm, cell⟩
  let e := valueEvent (fun u => (treatment u, z u)) (arm, cell)
  by_cases h : arm = a
  · subst arm
    have esame : e = valueEvent z cell ∩ₑ valueEvent treatment a := by
      unfold e
      rw [value_event_pair_eq, and_event_comm]
    have eq : eventMoment law e (weightedResidual law treatment outcome z a) =
        eventMoment law e (fun u => (outcome u - eventMean law e outcome) *
          (1 / propensity law treatment z a cell)) := by
      apply eventMoment_congr
      intro u _ hu
      obtain ⟨ht, hz⟩ := Prod.mk.inj (of_decide_eq_true hu)
      simp only [weightedResidual, ht, hz, outcomeRegression, esame]
      exact Rat.mul_comm _ _
    rw [eq, eventMoment_mul_const, residual_moment law e outcome (esame ▸ positive), Rat.zero_mul]
  · rw [← eventMoment_zero law e]
    apply eventMoment_congr
    intro u _ hu
    obtain ⟨ht, _⟩ := Prod.mk.inj (of_decide_eq_true hu)
    rw [weightedResidual, ht, ite_eq_right h]
    simp [Rat.div_def, Rat.zero_mul]

private theorem variance_congr (law : FiniteLaw Ω) (f g : Ω → Rat)
    (h : ∀ u ∈ law.atoms, f u = g u) : variance law f = variance law g := by
  have avg : expectation law f = expectation law g :=
    sum_congr _ _ _ (fun u hu => congrArg (law.weight u * ·) (h u hu))
  unfold variance
  change sumOver law.atoms (fun u => law.weight u * (f u - expectation law f) ^ 2) =
    sumOver law.atoms (fun u => law.weight u * (g u - expectation law g) ^ 2)
  apply sum_congr
  intro u hu
  rw [h u hu, avg]

/-- Lemma 4's exact variance comparison for a finite treatment contrast. -/
theorem supplementation_variance [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (law : FiniteLaw Ω) (treatment : Ω → A) (outcome : Ω → Rat) (b : Ω → B) (g : Ω → G)
    (levels : List A) (coef : A → Rat) (ci : law.IndependentGiven treatment g b)
    (positive : Overlap law treatment (fun u => (b u, g u)) levels) :
    adjustmentVariance law treatment outcome b levels coef =
      adjustmentVariance law treatment outcome (fun u => (b u, g u)) levels coef +
        variance law (fun u => sumOver levels (fun a => coef a *
          precisionIncrement law treatment outcome b g a u)) := by
  let z := fun u => (b u, g u)
  let x := fun u => (treatment u, z u)
  let q := fun u => sumOver levels (fun a => coef a * precisionIncrement law treatment outcome b g a u)
  let r := fun u => sumOver levels (fun a => coef a * weightedResidual law treatment outcome z a u)
  let m := fun c => sumOver levels (fun a => coef a * outcomeRegression law treatment outcome z a c)
  let qx := fun c : A × (B × G) => sumOver levels (fun a => coef a *
    (((if c.1 = a then 1 else 0) / propensity law treatment z a c.2 - 1) *
      (outcomeRegression law treatment outcome z a c.2 -
        outcomeRegression law treatment outcome b a c.2.1)))
  let fine := fun u => sumOver levels (fun a => coef a * adjustmentScore law treatment outcome z a u)
  have qzero : ∀ c ∈ values law z, eventMoment law (valueEvent z c) q = 0 := by
    intro c hc
    obtain ⟨u, hu, zc⟩ := mem_values law z c hc
    rw [show eventMoment law (valueEvent z c) q =
      sumOver levels (fun a => eventMoment law (valueEvent z c)
        (fun v => coef a * precisionIncrement law treatment outcome b g a v)) from eventMoment_sum _ _ _ _]
    rw [← sumOver_zero levels]
    apply sum_congr
    intro a ha
    simp only [Rat.mul_comm (coef a), eventMoment_mul_const]
    have pos := positive a ha u hu
    change law.mass (valueEvent z (z u) ∩ₑ valueEvent treatment a) ≠ 0 at pos
    rw [zc] at pos
    rw [precision_increment_cell_zero law treatment outcome b g a c pos, Rat.zero_mul]
  have rzero : ∀ c ∈ values law x, eventMoment law (valueEvent x c) r = 0 := by
    intro c hc
    obtain ⟨u, hu, xc⟩ := mem_values law x c hc
    rw [show eventMoment law (valueEvent x c) r =
      sumOver levels (fun a => eventMoment law (valueEvent x c)
        (fun v => coef a * weightedResidual law treatment outcome z a v)) from eventMoment_sum _ _ _ _]
    rw [← sumOver_zero levels]
    apply sum_congr
    intro a ha
    simp only [Rat.mul_comm (coef a), eventMoment_mul_const]
    have pos := positive a ha u hu
    change law.mass (valueEvent z (z u) ∩ₑ valueEvent treatment a) ≠ 0 at pos
    rw [show z u = c.2 from congrArg Prod.snd xc] at pos
    rw [weightedResidual_cell_zero law treatment outcome z a c pos, Rat.zero_mul]
  have split (u : Ω) : fine u = r u + m (z u) := by
    unfold fine r m
    rw [← sumOver_add]
    apply sum_congr
    intro a _
    rw [← Rat.mul_add]
    rfl
  have mean := expectation_eq_zero_of_cell_zero law z q qzero
  have cross : expectation law (fun u => fine u * q u) = 0 := by
    have hr : expectation law (fun u => r u * q u) = 0 :=
      expectation_mul_eq_zero_of_cell_zero law x r qx rzero
    have hm : expectation law (fun u => q u * m (z u)) = 0 :=
      expectation_mul_eq_zero_of_cell_zero law z q m qzero
    simp only [split, Rat.add_mul, expectation_add, hr, Rat.mul_comm (m _), hm, Rat.zero_add]
  have score (u : Ω) (hu : u ∈ law.atoms) :
      sumOver levels (fun a => coef a * adjustmentScore law treatment outcome b a u) = fine u + q u := by
    unfold fine q
    rw [← sumOver_add]
    apply sum_congr
    intro a ha
    have pos := supported_constituent law treatment z a (z u) (positive a ha u hu)
    have ep := propensity_pair_eq law treatment b g ci a (b u) (g u) pos
    unfold adjustmentScore precisionIncrement
    change coef a * _ = coef a * _ + coef a *
      (((if treatment u = a then 1 else 0) / propensity law treatment z a (z u) - 1) * _)
    change propensity law treatment z a (z u) = propensity law treatment b a (b u) at ep
    rw [ep]
    grind
  unfold adjustmentVariance
  rw [variance_congr law _ _ score]
  exact variance_add_of_orthogonal law fine q mean cross

/-- Adding precision variables cannot increase the adjustment variance. -/
theorem supplementation_variance_le [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (law : FiniteLaw Ω) (treatment : Ω → A) (outcome : Ω → Rat) (b : Ω → B) (g : Ω → G)
    (levels : List A) (coef : A → Rat) (ci : law.IndependentGiven treatment g b)
    (positive : Overlap law treatment (fun u => (b u, g u)) levels) :
    adjustmentVariance law treatment outcome (fun u => (b u, g u)) levels coef ≤
      adjustmentVariance law treatment outcome b levels coef := by
  rw [supplementation_variance law treatment outcome b g levels coef ci positive]
  have h := variance_nonnegative law (fun u => sumOver levels (fun a => coef a *
    precisionIncrement law treatment outcome b g a u))
  grind

private theorem coarse_outcome_regression_eq [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (law : FiniteLaw Ω) (treatment : Ω → A) (outcome : Ω → Rat) (b : Ω → B) (g : Ω → G)
    (ci : law.IndependentGiven outcome b (fun u => (treatment u, g u)))
    (a : A) (bc : B) (gc : G)
    (positive : law.mass (valueEvent (fun u => (b u, g u)) (bc, gc) ∩ₑ valueEvent treatment a) ≠ 0) :
    outcomeRegression law treatment outcome (fun u => (b u, g u)) a (bc, gc) =
      outcomeRegression law treatment outcome g a gc := by
  let e := valueEvent g gc ∩ₑ valueEvent treatment a
  have h := ci (a, gc)
  rw [value_event_pair_eq, and_event_comm (valueEvent treatment a)] at h
  have eq := eventMean_of_independent law e outcome b h (fun t => decide (t = bc)) id
  have events : e ∩ₑ valueEvent b bc =
      valueEvent (fun u => (b u, g u)) (bc, gc) ∩ₑ valueEvent treatment a := by
    unfold e
    rw [value_event_pair_eq, and_event_comm _ (valueEvent b bc), ← and_event_assoc]
  change law.mass (e ∩ₑ valueEvent b bc) ≠ 0 →
    eventMean law (e ∩ₑ valueEvent b bc) outcome = eventMean law e outcome at eq
  rw [events] at eq
  exact eq positive

private theorem inverse_propensity_moment [DecidableEq A] [DecidableEq Z] (law : FiniteLaw Ω)
    (treatment : Ω → A) (z : Ω → Z) (a : A) (c : Z)
    (positive : law.mass (valueEvent z c ∩ₑ valueEvent treatment a) ≠ 0) :
    law.mass (valueEvent z c ∩ₑ valueEvent treatment a) * (1 / propensity law treatment z a c) =
      law.mass (valueEvent z c) := by
  have hm : propensity law treatment z a c * law.mass (valueEvent z c) =
      law.mass (valueEvent z c ∩ₑ valueEvent treatment a) :=
    Rat.div_mul_cancel (supported_constituent law treatment z a c positive)
  have inv := Rat.mul_inv_cancel _ (propensity_ne_zero law treatment z a c positive)
  simp only [Rat.div_def, Rat.one_mul]
  grind

private theorem inverse_propensity_tower [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (law : FiniteLaw Ω) (treatment : Ω → A) (b : Ω → B) (g : Ω → G) (a : A) (gc : G)
    (positive : Overlap law treatment (fun u => (b u, g u)) [a]) :
    eventMoment law (valueEvent g gc ∩ₑ valueEvent treatment a)
      (fun u => 1 / propensity law treatment (fun v => (b v, g v)) a (b u, g u)) =
        law.mass (valueEvent g gc) := by
  let z := fun u => (b u, g u)
  let e := valueEvent g gc
  change eventMoment law (e ∩ₑ valueEvent treatment a)
    ((fun c => 1 / propensity law treatment z a c) ∘ z) = law.mass e
  rw [eventMoment_comp]
  have part : sumOver (values law z) (fun c => law.mass (e ∩ₑ valueEvent z c)) = law.mass e :=
    law.mass_sum_value z _ (nodup_distinctValues _) (fun _u hu =>
      (mem_distinctValues _ _).2 (List.mem_map_of_mem hu)) e
  rw [← part]
  apply sum_congr
  intro c hc
  by_cases he : c.2 = gc
  · have reduce : e ∩ₑ valueEvent z c = valueEvent z c := by
      funext u
      cases hz : valueEvent z c u
      · simp [andEvent, hz]
      · have hz' : z u = c := of_decide_eq_true hz
        have eq : g u = gc := (congrArg Prod.snd hz').trans he
        simp [andEvent, e, valueEvent, eq, hz']
    have reduce' : (e ∩ₑ valueEvent treatment a) ∩ₑ valueEvent z c =
        valueEvent z c ∩ₑ valueEvent treatment a := by
      rw [and_event_assoc, and_event_comm (valueEvent treatment a), ← and_event_assoc, reduce]
    rw [reduce, reduce']
    obtain ⟨u, hu, hzu⟩ := mem_values law z c hc
    have pos := positive a List.mem_cons_self u hu
    change law.mass (valueEvent z (z u) ∩ₑ valueEvent treatment a) ≠ 0 at pos
    rw [hzu] at pos
    exact inverse_propensity_moment law treatment z a c pos
  · have empty (u : Ω) : (e ∩ₑ valueEvent z c) u = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨hg, hz⟩ := Bool.and_eq_true_iff.mp h
      have eq : g u = gc := of_decide_eq_true hg
      have eq' : z u = c := of_decide_eq_true hz
      exact he ((congrArg Prod.snd eq').symm.trans eq)
    have zero : law.mass (e ∩ₑ valueEvent z c) = 0 := by
      simpa only [eventMoment_const, Rat.mul_one] using
        eventMoment_eq_zero_of_false law (e ∩ₑ valueEvent z c) (fun _ => 1) (fun u _ => empty u)
    have zero' : law.mass ((e ∩ₑ valueEvent z c) ∩ₑ valueEvent treatment a) = 0 :=
      law.submass_eq_zero (fun _ _ hu => (Bool.and_eq_true_iff.mp hu).1) zero
    rw [and_event_rotate, zero', Rat.zero_mul, zero]

/-- The difference between the full and reduced influence scores under outcome independence. -/
def deletionIncrement [DecidableEq A] [DecidableEq B] [DecidableEq G] (law : FiniteLaw Ω)
    (treatment : Ω → A) (outcome : Ω → Rat) (b : Ω → B) (g : Ω → G) (a : A) (u : Ω) : Rat :=
  if treatment u = a then
    (outcome u - outcomeRegression law treatment outcome g a (g u)) *
      (1 / propensity law treatment (fun v => (b v, g v)) a (b u, g u) -
        1 / propensity law treatment g a (g u))
  else 0

private theorem deletion_increment_cell_zero [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (law : FiniteLaw Ω) (treatment : Ω → A) (outcome : Ω → Rat) (b : Ω → B) (g : Ω → G)
    (a : A) (c : (A × G) × Rat)
    (ci : law.IndependentGiven outcome b (fun u => (treatment u, g u)))
    (positive : Overlap law treatment (fun u => (b u, g u)) [a])
    (supported : law.mass (valueEvent g c.1.2 ∩ₑ valueEvent treatment a) ≠ 0) :
    eventMoment law (valueEvent (fun u => ((treatment u, g u), outcome u)) c)
      (deletionIncrement law treatment outcome b g a) = 0 := by
  rcases c with ⟨⟨arm, gc⟩, yc⟩
  let x := fun u => (treatment u, g u)
  let cell := valueEvent (fun u => (x u, outcome u)) ((arm, gc), yc)
  by_cases h : arm = a
  · subst arm
    let e := valueEvent g gc ∩ₑ valueEvent treatment a
    let fine := fun bc => 1 / propensity law treatment (fun v => (b v, g v)) a (bc, gc)
    let coarse := 1 / propensity law treatment g a gc
    have events : cell = e ∩ₑ valueEvent outcome yc := by
      unfold cell e x
      rw [value_event_pair_eq, value_event_pair_eq, and_event_comm (valueEvent treatment a)]
    have ctrl : law.IndependentAt b outcome e := by
      have eq := (ci (a, gc)).symm
      simpa only [x, value_event_pair_eq, and_event_comm (valueEvent treatment a)] using eq
    have collapse : eventMoment law e (fine ∘ b) = law.mass (valueEvent g gc) := by
      rw [← inverse_propensity_tower law treatment b g a gc positive]
      apply eventMoment_congr
      intro u _ hu
      have hg : g u = gc := of_decide_eq_true (Bool.and_eq_true_iff.mp hu).1
      simp only [Function.comp_def, fine, hg]
    have collision : eventMoment law cell (fine ∘ b) * law.mass e =
        eventMoment law e (fine ∘ b) * law.mass cell := by
      rw [events]
      exact eventMoment_of_independent law e b outcome ctrl (fun y => decide (y = yc)) fine
    have coarse_eq : law.mass e * coarse = law.mass (valueEvent g gc) :=
      inverse_propensity_moment law treatment g a gc supported
    have fine_eq : eventMoment law cell (fine ∘ b) = law.mass cell * coarse := by
      have inv := Rat.mul_inv_cancel (law.mass e) supported
      rw [collapse, ← coarse_eq] at collision
      grind
    have eq : eventMoment law cell (deletionIncrement law treatment outcome b g a) =
        eventMoment law cell (fun u => (fine (b u) - coarse) *
          (yc - outcomeRegression law treatment outcome g a gc)) := by
      apply eventMoment_congr
      intro u _ hu
      obtain ⟨hx, hy⟩ := Prod.mk.inj (of_decide_eq_true hu)
      obtain ⟨ha, hg⟩ := Prod.mk.inj hx
      simp only [deletionIncrement, ha, hg, hy, coarse, fine]
      exact Rat.mul_comm _ _
    change eventMoment law cell _ = 0
    change eventMoment law cell (fun u => fine (b u)) = _ at fine_eq
    rw [eq, eventMoment_mul_const, eventMoment_sub, eventMoment_const, fine_eq, Rat.sub_self, Rat.zero_mul]
  · change eventMoment law cell _ = 0
    rw [← eventMoment_zero law cell]
    apply eventMoment_congr
    intro u _ hu
    obtain ⟨hx, _⟩ := Prod.mk.inj (of_decide_eq_true hu)
    have ht := (Prod.mk.inj hx).1
    rw [deletionIncrement, ht, ite_eq_right h]

/-- Lemma 5's variance decomposition for a finite treatment contrast. -/
theorem deletion_variance [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (law : FiniteLaw Ω) (treatment : Ω → A) (outcome : Ω → Rat) (b : Ω → B) (g : Ω → G)
    (levels : List A) (coef : A → Rat)
    (ci : law.IndependentGiven outcome b (fun u => (treatment u, g u)))
    (positive : Overlap law treatment (fun u => (b u, g u)) levels) :
    adjustmentVariance law treatment outcome (fun u => (b u, g u)) levels coef =
      adjustmentVariance law treatment outcome g levels coef +
        variance law (fun u => sumOver levels (fun a => coef a *
          deletionIncrement law treatment outcome b g a u)) := by
  let z := fun u => (b u, g u)
  let x := fun u => ((treatment u, g u), outcome u)
  let q := fun u => sumOver levels (fun a => coef a * deletionIncrement law treatment outcome b g a u)
  let base := fun u => sumOver levels (fun a => coef a * adjustmentScore law treatment outcome g a u)
  let basex := fun c : (A × G) × Rat => sumOver levels (fun a => coef a *
    ((if c.1.1 = a then 1 else 0) / propensity law treatment g a c.1.2 *
      (c.2 - outcomeRegression law treatment outcome g a c.1.2) +
        outcomeRegression law treatment outcome g a c.1.2))
  have qzero : ∀ c ∈ values law x, eventMoment law (valueEvent x c) q = 0 := by
    intro c hc
    obtain ⟨u, hu, xc⟩ := mem_values law x c hc
    rw [show eventMoment law (valueEvent x c) q =
      sumOver levels (fun a => eventMoment law (valueEvent x c)
        (fun v => coef a * deletionIncrement law treatment outcome b g a v)) from eventMoment_sum _ _ _ _]
    rw [← sumOver_zero levels]
    apply sum_congr
    intro a ha
    simp only [Rat.mul_comm (coef a), eventMoment_mul_const]
    have pos : Overlap law treatment z [a] := by
      intro a' ha'
      have eq : a' = a := List.mem_singleton.mp ha'
      subst a'
      exact positive a ha
    have ng : law.mass (valueEvent g c.1.2 ∩ₑ valueEvent treatment a) ≠ 0 := by
      have gval : g u = c.1.2 := congrArg (fun a => a.1.2) xc
      rw [← gval]
      apply mass_ne_zero_of_sub_mass law (e := valueEvent z (z u) ∩ₑ valueEvent treatment a)
      · intro v _ hv
        obtain ⟨hz, ht⟩ := Bool.and_eq_true_iff.mp hv
        have hgv : g v = g u := congrArg Prod.snd (of_decide_eq_true hz)
        exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hgv, ht⟩
      · exact positive a ha u hu
    rw [deletion_increment_cell_zero law treatment outcome b g a c ci pos ng, Rat.zero_mul]
  have mean := expectation_eq_zero_of_cell_zero law x q qzero
  have cross : expectation law (fun u => base u * q u) = 0 := by
    simp only [Rat.mul_comm (base _)]
    exact expectation_mul_eq_zero_of_cell_zero law x q basex qzero
  have score (u : Ω) (hu : u ∈ law.atoms) :
      sumOver levels (fun a => coef a * adjustmentScore law treatment outcome z a u) = base u + q u := by
    unfold base q
    rw [← sumOver_add]
    apply sum_congr
    intro a ha
    have eq := coarse_outcome_regression_eq law treatment outcome b g ci a (b u) (g u) (positive a ha u hu)
    unfold adjustmentScore deletionIncrement
    change outcomeRegression law treatment outcome z a (z u) = outcomeRegression law treatment outcome g a (g u) at eq
    rw [eq]
    by_cases ht : treatment u = a
    · simp only [ht, ↓reduceIte]
      grind
    · simp only [ht, ↓reduceIte, Rat.div_def, Rat.zero_mul, Rat.mul_zero, Rat.zero_add, Rat.add_zero]
  unfold adjustmentVariance
  rw [variance_congr law _ _ score]
  exact variance_add_of_orthogonal law base q mean cross

/-- Deleting variables conditionally independent of the outcome cannot increase the variance. -/
theorem deletion_variance_le [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (law : FiniteLaw Ω) (treatment : Ω → A) (outcome : Ω → Rat) (b : Ω → B) (g : Ω → G)
    (levels : List A) (coef : A → Rat)
    (ci : law.IndependentGiven outcome b (fun u => (treatment u, g u)))
    (positive : Overlap law treatment (fun u => (b u, g u)) levels) :
    adjustmentVariance law treatment outcome g levels coef ≤
      adjustmentVariance law treatment outcome (fun u => (b u, g u)) levels coef := by
  rw [deletion_variance law treatment outcome b g levels coef ci positive]
  have h := variance_nonnegative law (fun u => sumOver levels (fun a => coef a *
    deletionIncrement law treatment outcome b g a u))
  grind

/-- Theorem 6 for finite laws under the treatment and outcome conditional independences.
The first increment is Lemma 4's `cᵀ Var(Q) c`. The second is the variance of the
score removed in Lemma 5. -/
theorem comparison_variance [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (law : FiniteLaw Ω) (treatment : Ω → A) (outcome : Ω → Rat) (b : Ω → B) (g : Ω → G)
    (levels : List A) (coef : A → Rat)
    (precision : law.IndependentGiven treatment g b)
    (overadjustment : law.IndependentGiven outcome b (fun u => (treatment u, g u)))
    (positive : Overlap law treatment (fun u => (b u, g u)) levels) :
    adjustmentVariance law treatment outcome b levels coef =
      adjustmentVariance law treatment outcome g levels coef +
        variance law (fun u => sumOver levels (fun a => coef a *
          precisionIncrement law treatment outcome b g a u)) +
        variance law (fun u => sumOver levels (fun a => coef a *
          deletionIncrement law treatment outcome b g a u)) := by
  rw [supplementation_variance law treatment outcome b g levels coef precision positive,
    deletion_variance law treatment outcome b g levels coef overadjustment positive]
  grind

/-- The variance comparison holds for every finite contrast, including a single treatment mean. -/
theorem comparison_variance_le [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (law : FiniteLaw Ω) (treatment : Ω → A) (outcome : Ω → Rat) (b : Ω → B) (g : Ω → G)
    (levels : List A) (coef : A → Rat)
    (precision : law.IndependentGiven treatment g b)
    (overadjustment : law.IndependentGiven outcome b (fun u => (treatment u, g u)))
    (positive : Overlap law treatment (fun u => (b u, g u)) levels) :
    adjustmentVariance law treatment outcome g levels coef ≤
      adjustmentVariance law treatment outcome b levels coef :=
  Rat.le_trans (deletion_variance_le law treatment outcome b g levels coef overadjustment positive)
    (supplementation_variance_le law treatment outcome b g levels coef precision positive)

end

end OpenCausalScience.Papers.RotnitzkySmucler2020.EfficientAdjustment
