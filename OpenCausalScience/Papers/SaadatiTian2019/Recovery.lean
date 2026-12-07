module
public import OpenCausalScience.Probability.ConditionalIndependence
public import OpenCausalScience.Papers.CorreaTianBareinboim2018.Recovery

/-! # Proposition 1 on finite rational distributions

Saadati and Tian (ECML PKDD 2019, camera-ready), Definition 5 and
[Proposition 1](https://faculty.sites.iastate.edu/jtian/files/inline-files/ecml-19-cmr.pdf#page=7).
The proof in the paper says that condition (a) gives the adjustment formula,
Eq. (1), and that conditions (b) and (c) turn Eq. (1) into the m-adjustment
formula, Eq. (2). This file proves the second step for a finite rational
distribution. The independences `Y ⊥ R_W | X, Z` and `Z ⊥ R_W` stand for
the two d-separations through the global Markov property. They and the
identification of the effect by Eq. (1) are explicit hypotheses.

The observables `x`, `y`, `z` and `r` read the blocks `X`, `Y`, `Z` and `R_W`
of an outcome, and `r = rv` is the event `R_W = 1`. Conditionals with a null
conditioning event are zero. The sums range over any list of covariate
values, since the identity holds term by term.
-/

namespace OpenCausalScience.Papers.SaadatiTian2019.Recovery

open OpenCausalScience.Probability FiniteLaw
open CorreaTianBareinboim2018.Recovery (sumOver sum_congr)

@[expose] public section

variable {Ω X Y Z R : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq R]

/-- `P(a | b)`, zero when `P(b) = 0`. -/
def cond (law : FiniteLaw Ω) (a b : Ω → Bool) : Rat := law.mass (andEvent a b) / law.mass b

def always : Ω → Bool := fun _ => true

/-- Eq. (1): `∑_z P(y | x, z) P(z)`. -/
def adjustment (law : FiniteLaw Ω) (x : Ω → X) (y : Ω → Y) (z : Ω → Z) (zs : List Z)
    (xv : X) (yv : Y) : Rat :=
  sumOver zs fun zv =>
    cond law (valueEvent y yv) (andEvent (valueEvent x xv) (valueEvent z zv)) *
      cond law (valueEvent z zv) always

/-- Eq. (2): `∑_z P(y | x, z, R_W = 1) P(z | R_W = 1)`. -/
def mAdjustment (law : FiniteLaw Ω) (x : Ω → X) (y : Ω → Y) (z : Ω → Z) (r : Ω → R)
    (zs : List Z) (xv : X) (yv : Y) (rv : R) : Rat :=
  sumOver zs fun zv =>
    cond law (valueEvent y yv)
        (andEvent (andEvent (valueEvent x xv) (valueEvent z zv)) (valueEvent r rv)) *
      cond law (valueEvent z zv) (valueEvent r rv)

private theorem div_eq_div_of_mul_eq {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d = c * b) : a / b = c / d := by
  calc a / b = a * d / d / b := by rw [Rat.mul_div_cancel hd]
    _ = c * b / d / b := by rw [h]
    _ = c / d * b / b := by
      simp only [Rat.div_def, Rat.mul_assoc, Rat.mul_comm b]
    _ = c / d := Rat.mul_div_cancel hb

private theorem ne_zero_of_pos {a : Rat} (h : 0 < a) : a ≠ 0 := Rat.ne_of_gt h

private theorem pos_of_sub (law : FiniteLaw Ω) {sub event : Ω → Bool}
    (h : ∀ ω, sub ω = true → event ω = true) (positive : 0 < law.mass sub) : 0 < law.mass event :=
  Rat.not_le.mp fun le => Rat.not_le.mpr positive
    (Rat.le_trans (law.mass_mono fun ω _ hs => h ω hs) le)

/-- Conditioning on `R_W = 1` leaves `P(y | e)` unchanged when `Y ⊥ R_W` within `e`. -/
theorem cond_response_eq (law : FiniteLaw Ω) (y : Ω → Y) (r : Ω → R) (e : Ω → Bool) (yv : Y)
    (rv : R) (ci : law.IndependentAt y r e)
    (positive : 0 < law.mass (andEvent e (valueEvent r rv))) :
    cond law (valueEvent y yv) (andEvent e (valueEvent r rv)) = cond law (valueEvent y yv) e := by
  have cross := ci (fun a => decide (a = yv)) (fun b => decide (b = rv))
  change law.mass (andEvent e (andEvent (valueEvent y yv) (valueEvent r rv))) * law.mass e =
    law.mass (andEvent e (valueEvent y yv)) * law.mass (andEvent e (valueEvent r rv)) at cross
  have joint : andEvent (valueEvent y yv) (andEvent e (valueEvent r rv)) =
      andEvent e (andEvent (valueEvent y yv) (valueEvent r rv)) := by
    funext ω
    simp only [andEvent]
    cases valueEvent y yv ω <;> cases e ω <;> rfl
  have single : andEvent (valueEvent y yv) e = andEvent e (valueEvent y yv) := by
    funext ω
    exact Bool.and_comm _ _
  have base : 0 < law.mass e := pos_of_sub law (fun ω h => (Bool.and_eq_true_iff.mp h).1) positive
  unfold cond
  rw [joint, single]
  exact div_eq_div_of_mul_eq (ne_zero_of_pos positive) (ne_zero_of_pos base) cross

private theorem cond_zero (law : FiniteLaw Ω) (a b : Ω → Bool) (zero : law.mass a = 0) :
    cond law a b = 0 := by
  unfold cond
  rw [law.mass_and_eq_zero b zero, Rat.div_def, Rat.zero_mul]

/-- The second step of Proposition 1: with `Y ⊥ R_W | X, Z`, `Z ⊥ R_W` and
positive `P(x, z, R_W = 1)` whenever `P(z) > 0`, Eq. (2) equals Eq. (1). -/
theorem m_adjustment_eq_adjustment (law : FiniteLaw Ω) (x : Ω → X) (y : Ω → Y) (z : Ω → Z)
    (r : Ω → R) (zs : List Z) (xv : X) (yv : Y) (rv : R)
    (outcome : law.IndependentGiven y r (fun ω => (x ω, z ω)))
    (covariates : law.IndependentAt z r always)
    (overlap : ∀ zv ∈ zs, 0 < law.mass (valueEvent z zv) →
      0 < law.mass (andEvent (andEvent (valueEvent x xv) (valueEvent z zv)) (valueEvent r rv))) :
    mAdjustment law x y z r zs xv yv rv = adjustment law x y z zs xv yv := by
  apply sum_congr
  intro zv member
  by_cases zero : law.mass (valueEvent z zv) = 0
  · rw [cond_zero law _ _ zero, cond_zero law _ _ zero, Rat.mul_zero, Rat.mul_zero]
  · have positive : 0 < law.mass (valueEvent z zv) :=
      Rat.lt_of_le_of_ne (law.mass_nonnegative _) (Ne.symm zero)
    have cell := overlap zv member positive
    have stratum : valueEvent (fun ω => (x ω, z ω)) (xv, zv) =
        andEvent (valueEvent x xv) (valueEvent z zv) := by
      funext ω
      simp [valueEvent, andEvent]
    have outcomeCell : law.IndependentAt y r (andEvent (valueEvent x xv) (valueEvent z zv)) :=
      stratum ▸ outcome (xv, zv)
    have response : 0 < law.mass (andEvent always (valueEvent r rv)) :=
      pos_of_sub law (fun ω h => by simp [andEvent, always] at h ⊢; exact h.2) cell
    rw [cond_response_eq law y r _ yv rv outcomeCell cell]
    have covariateTerm := cond_response_eq law z r always zv rv covariates response
    change cond law (valueEvent z zv) (valueEvent r rv) = cond law (valueEvent z zv) always
      at covariateTerm
    rw [covariateTerm]

/-- Proposition 1 with its graphical steps as hypotheses: if Eq. (1)
identifies the effect, Eq. (2) identifies it too. -/
theorem proposition1 (law : FiniteLaw Ω) (x : Ω → X) (y : Ω → Y) (z : Ω → Z) (r : Ω → R)
    (zs : List Z) (xv : X) (yv : Y) (rv : R) (effect : Rat)
    (identified : effect = adjustment law x y z zs xv yv)
    (outcome : law.IndependentGiven y r (fun ω => (x ω, z ω)))
    (covariates : law.IndependentAt z r always)
    (overlap : ∀ zv ∈ zs, 0 < law.mass (valueEvent z zv) →
      0 < law.mass (andEvent (andEvent (valueEvent x xv) (valueEvent z zv)) (valueEvent r rv))) :
    effect = mAdjustment law x y z r zs xv yv rv := by
  rw [identified, m_adjustment_eq_adjustment law x y z r zs xv yv rv outcome covariates overlap]

end

end OpenCausalScience.Papers.SaadatiTian2019.Recovery
