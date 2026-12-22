import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointPropensityGeneralOutcome
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointFiniteScore

/-! The treatment-table and common finite-score definitions coincide on
actual joint rows with an independent outcome. -/

namespace NPAdjustment.JointPropensity.ScoreBridge

open NPAdjustment.JointFiniteProxy
open scoped BigOperators Classical

variable {Ω S A Y : Type*} [Fintype Ω] [Fintype S] [Fintype A] [Fintype Y]

theorem partitionIntegral {T : Type*} [Fintype T] [DecidableEq T]
    (mass : Ω → ℝ) (record : Ω → T) (wanted : Ω → Prop) [DecidablePred wanted] (f : T → ℝ) :
    (∑ u, if wanted u then mass u * f (record u) else 0) =
      ∑ t, (∑ u, if wanted u ∧ record u = t then mass u else 0) * f t := by
  calc
    _ = ∑ u, ∑ t, if wanted u ∧ record u = t then mass u * f t else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : wanted u <;> simp [h]
    _ = ∑ t, ∑ u, if wanted u ∧ record u = t then mass u * f t else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : wanted u ∧ record u = t <;> simp [h]

variable [DecidableEq S] [DecidableEq A] [DecidableEq Y]
variable (mass : Ω → ℝ) (act : Ω → A) (stratum : Ω → S) (obsY : Ω → Y)
variable (p : S → ℝ) (e : S → A → ℝ) (q : Y → ℝ)

omit [Fintype S] [Fintype A] in
private theorem actionIntegral (cell : ∀ s a b,
    (∑ u, if (act u = a ∧ stratum u = s) ∧ obsY u = b then mass u else 0) = p s * e s a * q b)
    (s : S) (a : A) (f : Y → ℝ) :
    (∑ u, if act u = a ∧ stratum u = s then mass u * f (obsY u) else 0) =
      (p s * e s a) * average q f := by
  rw [partitionIntegral mass obsY (fun u => act u = a ∧ stratum u = s) f]
  simp_rw [cell s a]
  unfold average
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem integratedFactor (cell : ∀ s a b,
    (∑ u, if (act u = a ∧ stratum u = s) ∧ obsY u = b then mass u else 0) = p s * e s a * q b)
    (f : S → A → Y → ℝ) :
    (∑ u, mass u * f (stratum u) (act u) (obsY u)) =
      average p (fun s => average (e s) (fun a => average q (f s a))) := by
  calc
    _ = ∑ t : A × S × Y,
        (∑ u, if (act u, stratum u, obsY u) = t then mass u else 0) * f t.2.1 t.1 t.2.2 := by
      simpa only [ite_true, true_and] using
        partitionIntegral mass (fun u => (act u, stratum u, obsY u)) (fun _ => True)
          (fun t => f t.2.1 t.1 t.2.2)
    _ = ∑ a, ∑ s, ∑ b, p s * e s a * q b * f s a b := by
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro b _
      congr 1
      rw [← cell s a b]
      apply Finset.sum_congr rfl
      intro u _
      have eq : (act u, stratum u, obsY u) = (a, s, b) ↔
          (act u = a ∧ stratum u = s) ∧ obsY u = b := by simp [and_assoc]
      by_cases h : (act u, stratum u, obsY u) = (a, s, b)
      · rw [ite_eq_left h, ite_eq_left (eq.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (eq.mpr h'))]
    _ = _ := by
      rw [Finset.sum_comm]
      unfold average
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring

/-- If raw cells factor as the stratum marginal, treatment propensity,
and independent outcome law, the common finite adjustment variance is
exactly the table's average of conditional independent-outcome variances. -/
theorem finite_score_of_independent_rows
    (total : ∑ u, mass u = 1) (pPos : ∀ s, 0 < p s) (ePos : ∀ s a, 0 < e s a)
    (eTotal : ∀ s, ∑ a, e s a = 1) (qTotal : ∑ b, q b = 1)
    (cell : ∀ s a b, (∑ u, if (act u = a ∧ stratum u = s) ∧ obsY u = b then mass u else 0) =
      p s * e s a * q b)
    (coeff : A → ℝ) (y : Y → ℝ) :
    adjustmentVariance mass act stratum coeff (y ∘ obsY) =
      average p (fun s => independentSquare coeff (e s) q y) := by
  let m : A → ℝ := fun _ => average q y
  let center := contrast coeff m
  have cellMass_eq (s : S) (a : A) : cellMass mass act stratum a s = p s * e s a := by
    have h := actionIntegral mass act stratum obsY p e q cell s a (fun _ => 1)
    simpa only [cellMass, mul_one, average_const, qTotal] using h
  have stratumMass (s : S) : (∑ u, if stratum u = s then mass u else 0) = p s := by
    calc
      _ = ∑ a, cellMass mass act stratum a s := by
        have h := partitionIntegral mass act (fun u => stratum u = s) (fun _ => 1)
        simpa only [cellMass, mul_one, and_comm] using h
      _ = p s := by simp_rw [cellMass_eq]; rw [← Finset.mul_sum, eTotal, mul_one]
  have e_eq (a : A) (s : S) : propensity mass act stratum a s = e s a := by
    unfold propensity
    rw [cellMass_eq, stratumMass]
    apply (div_eq_iff (pPos s).ne').mpr
    ring
  have m_eq (a : A) (s : S) : regression mass act stratum (y ∘ obsY) a s = m a := by
    unfold regression
    rw [show (∑ u, if act u = a ∧ stratum u = s then mass u * (y ∘ obsY) u else 0) =
      (p s * e s a) * average q y from actionIntegral mass act stratum obsY p e q cell s a y,
      cellMass_eq]
    apply (div_eq_iff (mul_pos (pPos s) (ePos s a)).ne').mpr
    change _ = average q y * (p s * e s a)
    ring
  have center_eq (a : A) : meanFromRegression mass act stratum (y ∘ obsY) a = m a := by
    unfold meanFromRegression
    simp_rw [m_eq]
    rw [← Finset.sum_mul, total, one_mul]
  have score (u : Ω) : adjustmentScore mass act stratum coeff (y ∘ obsY) u =
      influenceAt coeff (e (stratum u)) m (fun _ => y) center (act u) (obsY u) := by
    unfold adjustmentScore
    simp_rw [m_eq, center_eq, e_eq]
    have summand (a : A) : coeff a * ((if act u = a then
          ((y ∘ obsY) u - m a) / e (stratum u) a else 0) + m a - m a) =
        if act u = a then coeff a * ((y (obsY u) - m a) / e (stratum u) a) else 0 := by
      by_cases h : act u = a <;> simp [h, Function.comp_apply]
    simp_rw [summand]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, influenceAt, center, sub_self, add_zero]
    ring
  unfold adjustmentVariance
  dsimp only
  simp_rw [score]
  rw [integratedFactor mass act stratum obsY p e q cell
      (fun s a b => influenceAt coeff (e s) m (fun _ => y) center a b ^ 2),
    integratedFactor mass act stratum obsY p e q cell
      (fun s a b => influenceAt coeff (e s) m (fun _ => y) center a b)]
  have zero (s : S) : average (e s) (fun a => average q (fun b =>
      influenceAt coeff (e s) m (fun _ => y) center a b)) = 0 := by
    rw [influence_stratum_mean coeff (e s) m (fun _ => q) (fun _ => y) center
      (eTotal s) (fun _ => qTotal) (fun _ => rfl)]
    exact sub_self center
  simp only [zero, average_const, mul_zero, zero_pow (by decide : (2 : Nat) ≠ 0), sub_zero]
  rfl

variable {Extra : Type*} [Fintype Extra] [DecidableEq Extra] [Nonempty Extra] [Nonempty A]

/-- Both variance definitions now refer to the very same raw full-law rows:
the coarse score conditions on `stratum` and the fine score on `(stratum, added)`. -/
theorem treatmentTable_common_scores (law : TreatmentTable S Extra A)
    (added : Ω → Extra) (total : ∑ u, mass u = 1) (outcomeTotal : ∑ b, q b = 1)
    (observed : ∀ s d a b,
      (∑ u, if stratum u = s ∧ added u = d ∧ act u = a ∧ obsY u = b then mass u else 0) =
        law.cell s d a * q b) (coeff : A → ℝ) (y : Y → ℝ) :
    (adjustmentVariance mass act stratum coeff (y ∘ obsY) = law.independentCoarseVariance coeff q y) ∧
      adjustmentVariance mass act (fun u => (stratum u, added u)) coeff (y ∘ obsY) =
        law.independentFineVariance coeff q y := by
  have fineFactor (s : S) (d : Extra) (a : A) :
      law.cell s d a = (law.coarseMass s * law.addedGiven s d) * law.finePropensity s d a := by
    have h := law.fine_outcome_factorization s d a false
    unfold TreatmentTable.fairOutcomeCell at h
    linarith only [h]
  have coarseFactor (s : S) (a : A) :
      (∑ d, law.cell s d a) = law.coarseMass s * law.coarsePropensity s a := by
    have h := law.coarse_outcome_factorization s a false
    unfold TreatmentTable.fairOutcomeCell at h
    rw [← Finset.sum_div] at h
    linarith only [h]
  have fineCells (s : S × Extra) (a : A) (b : Y) :
      (∑ u, if (act u = a ∧ (stratum u, added u) = s) ∧ obsY u = b then mass u else 0) =
        (law.coarseMass s.1 * law.addedGiven s.1 s.2) * law.finePropensity s.1 s.2 a * q b := by
    rw [← fineFactor]
    rw [← observed s.1 s.2 a b]
    apply Finset.sum_congr rfl
    intro u _
    have agree : ((act u = a ∧ (stratum u, added u) = s) ∧ obsY u = b) ↔
        stratum u = s.1 ∧ added u = s.2 ∧ act u = a ∧ obsY u = b := by
      rcases s with ⟨z, d⟩
      simp only [Prod.mk.injEq]
      exact ⟨fun ⟨⟨hA, hZ, hD⟩, hY⟩ => ⟨hZ, hD, hA, hY⟩,
        fun ⟨hZ, hD, hA, hY⟩ => ⟨⟨hA, hZ, hD⟩, hY⟩⟩
    by_cases h : (act u = a ∧ (stratum u, added u) = s) ∧ obsY u = b
    · rw [ite_eq_left h, ite_eq_left (agree.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (agree.mpr h'))]
  have coarseCells (s : S) (a : A) (b : Y) :
      (∑ u, if (act u = a ∧ stratum u = s) ∧ obsY u = b then mass u else 0) =
        law.coarseMass s * law.coarsePropensity s a * q b := by
    have partition := partitionIntegral mass added
      (fun u => (act u = a ∧ stratum u = s) ∧ obsY u = b) (fun _ => 1)
    simp only [mul_one] at partition
    rw [partition, ← coarseFactor, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    rw [← observed s d a b]
    apply Finset.sum_congr rfl
    intro u _
    have agree : (((act u = a ∧ stratum u = s) ∧ obsY u = b) ∧ added u = d) ↔
        stratum u = s ∧ added u = d ∧ act u = a ∧ obsY u = b :=
      ⟨fun ⟨⟨⟨hA, hZ⟩, hY⟩, hD⟩ => ⟨hZ, hD, hA, hY⟩,
        fun ⟨hZ, hD, hA, hY⟩ => ⟨⟨⟨hA, hZ⟩, hY⟩, hD⟩⟩
    by_cases h : ((act u = a ∧ stratum u = s) ∧ obsY u = b) ∧ added u = d
    · rw [ite_eq_left h, ite_eq_left (agree.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (agree.mpr h'))]
  constructor
  · exact finite_score_of_independent_rows mass act stratum obsY law.coarseMass law.coarsePropensity q
      total law.coarseMass_pos law.coarsePropensity_pos law.coarsePropensity_total outcomeTotal coarseCells coeff y
  · have fineScore := finite_score_of_independent_rows mass act (fun u => (stratum u, added u)) obsY
      (fun s : S × Extra => law.coarseMass s.1 * law.addedGiven s.1 s.2)
      (fun s => law.finePropensity s.1 s.2) q total
      (fun s => mul_pos (law.coarseMass_pos s.1) (law.addedGiven_pos s.1 s.2))
      (fun s => law.finePropensity_pos s.1 s.2) (fun s => law.finePropensity_total s.1 s.2)
      outcomeTotal fineCells coeff y
    rw [fineScore]
    unfold average TreatmentTable.independentFineVariance
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    change (∑ d, (law.coarseMass s * law.addedGiven s d) *
      independentSquare coeff (law.finePropensity s d) q y) =
      law.coarseMass s * (∑ d, law.addedGiven s d * independentSquare coeff (law.finePropensity s d) q y)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

end NPAdjustment.JointPropensity.ScoreBridge

#print axioms NPAdjustment.JointPropensity.ScoreBridge.partitionIntegral
#print axioms NPAdjustment.JointPropensity.ScoreBridge.finite_score_of_independent_rows
#print axioms NPAdjustment.JointPropensity.ScoreBridge.treatmentTable_common_scores
