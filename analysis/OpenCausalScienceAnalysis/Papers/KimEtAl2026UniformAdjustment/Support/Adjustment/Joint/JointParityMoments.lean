import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointParityBits
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointWitness
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.ParityWitness

/-!
The parity path carries exact moments under independent fair binary roots.
An incomplete report can be augmented by any observable independent of the
path. Flipping the missing report pairs root configurations in each cell.
-/

namespace NPAdjustment.JointParity

open scoped BigOperators

def reportEquiv (n : Nat) : Bits n ≃ Bits n where
  toFun := reports
  invFun := roots
  left_inv := roots_reports
  right_inv := reports_roots

def flipEquiv {n : Nat} (j : Fin (n + 1)) : Bits n ≃ Bits n where
  toFun b := flipReport b j
  invFun b := flipReport b j
  left_inv := fun b => flipReport_involutive b j
  right_inv := fun b => flipReport_involutive b j

def flipRoot {n : Nat} (j : Fin (n + 1)) : Bits n ≃ Bits n :=
  ((reportEquiv n).trans (flipEquiv j)).trans (reportEquiv n).symm

theorem reports_flipRoot {n : Nat} (j : Fin (n + 1)) (b : Bits n) :
    reports (flipRoot j b) = flipReport (reports b) j :=
  reports_roots _

theorem last_flipRoot {n : Nat} (j : Fin (n + 1)) (b : Bits n) :
    flipRoot j b (Fin.last n) = !(b (Fin.last n)) := by
  change roots (flipReport (reports b) j) (Fin.last n) = !(b (Fin.last n))
  rw [roots_flip_last, roots_reports]

noncomputable def outcome {n : Nat} (b : Bits n) : ℝ := Parity.spin (b (Fin.last n))

theorem outcome_flipRoot {n : Nat} (j : Fin (n + 1)) (b : Bits n) :
    outcome (flipRoot j b) = -outcome b := by
  unfold outcome
  rw [last_flipRoot]
  cases b (Fin.last n) <;> simp

theorem outcome_sq {n : Nat} (b : Bits n) : outcome b ^ 2 = 1 := by
  rw [pow_two]
  exact Parity.spin_mul_self _

noncomputable def uniformWeight (n : Nat) (_b : Bits n) : ℝ :=
  (Fintype.card (Bits n) : ℝ)⁻¹

theorem uniformWeight_normalized (n : Nat) : ∑ b, uniformWeight n b = 1 := by
  simp [uniformWeight, nsmul_eq_mul]

private theorem flip_retains {n : Nat} (j : Fin (n + 1))
    (S : Fin (n + 1) → Prop) (hj : ¬ S j) (b : Bits n) :
    ∀ i, S i → flipReport b j i = b i := by
  intro i hi
  have neq : i ≠ j := fun he => hj (he ▸ hi)
  exact ite_eq_right neq

/-- The outcome numerator vanishes in every observable cell that depends
on a proper subset of the reports. No positivity of the cell is needed. -/
theorem omitted_report_moment_zero {n : Nat} {Stratum : Type*} [DecidableEq Stratum]
    (j : Fin (n + 1)) (S : Fin (n + 1) → Prop) (hj : ¬ S j)
    (observe : Bits n → Stratum)
    (restricted : ∀ a b, (∀ i, S i → a i = b i) → observe a = observe b)
    (s : Stratum) :
    (∑ b, if observe (reports b) = s then uniformWeight n b * outcome b else 0) = 0 := by
  classical
  let f : Bits n → ℝ := fun b =>
    if observe (reports b) = s then uniformWeight n b * outcome b else 0
  have hflip (b : Bits n) : f (flipRoot j b) = -f b := by
    dsimp [f]
    rw [reports_flipRoot, restricted _ _ (flip_retains j S hj (reports b)), outcome_flipRoot]
    by_cases h : observe (reports b) = s <;> simp [h, uniformWeight]
  have hs : (∑ b, f b) = ∑ b, -f b := by
    apply Fintype.sum_equiv (flipRoot j)
    intro b
    rw [hflip, neg_neg]
  rw [Finset.sum_neg_distrib] at hs
  change (∑ b, f b) = 0
  linarith

theorem outcome_mean (n : Nat) : average (uniformWeight n) (@outcome n) = 0 := by
  classical
  simpa [average] using omitted_report_moment_zero
    (Fin.last n) (fun _ => False) (fun h => h) (fun _ => ()) (fun _ _ _ => rfl) ()

theorem outcome_second_moment (n : Nat) :
    average (uniformWeight n) (fun b => outcome b ^ 2) = 1 := by
  simp [average, outcome_sq, uniformWeight_normalized]

/-- At any positive incomplete-report cell, the conditional mean is zero
and conditional variance one. At a complete report the outcome is known. -/
theorem retained_cell_moments {n : Nat} {Stratum : Type*} [DecidableEq Stratum]
    (j : Fin (n + 1)) (S : Fin (n + 1) → Prop) (hj : ¬ S j)
    (observe : Bits n → Stratum)
    (restricted : ∀ a b, (∀ i, S i → a i = b i) → observe a = observe b)
    (s : Stratum)
    (mass : ℝ)
    (hmass : mass = ∑ b, if observe (reports b) = s then uniformWeight n b else 0)
    (positive : 0 < mass) :
    (∑ b, if observe (reports b) = s then uniformWeight n b * outcome b else 0) / mass = 0 ∧
    (∑ b, if observe (reports b) = s then uniformWeight n b * outcome b ^ 2 else 0) / mass = 1 := by
  constructor
  · rw [omitted_report_moment_zero j S hj observe restricted, zero_div]
  · simpa [outcome_sq, ← hmass] using div_self (ne_of_gt positive)

theorem outcome_recovered_from_reports {n : Nat} (b : Bits n) :
    outcome (roots (reports b)) = outcome b := by rw [roots_reports]

variable {Index : Type*} {Level : Index → Type*}
variable [Fintype Index] [DecidableEq Index] [∀ i, Fintype (Level i)]

/-- For the actual randomized product-treatment experiment, the exact
contrast-variance decrease of keeping the full path report is positive. -/
theorem strict_report_variance (n : Nat) (j : Index) (x y : Level j) (hxy : x ≠ y)
    (coeff : (∀ i, Level i) → ℝ) (nonzero : ∃ a, coeff a ≠ 0) :
    ∃ p : ∀ i, Level i → ℝ, (∀ i z, 0 < p i z) ∧
      (∀ i, ∑ z, p i z = 1) ∧
      let mass := JointWitness.jointMass p
      average (uniformWeight n) (fun b =>
        varianceStratum coeff mass (fun _ => outcome b) (fun _ => 0) 0) <
      varianceStratum coeff mass (fun _ => 0) (fun _ => 1) 0 := by
  obtain ⟨p, positive, normalized, strict⟩ :=
    JointWitness.shared_signal_strict_precision_product j x y hxy coeff (fun _ => 0) nonzero
      (uniformWeight n) outcome (fun _ _ => 0) 1 1 0 one_ne_zero zero_lt_one
      (uniformWeight_normalized n) (outcome_mean n) (outcome_second_moment n)
  have v (_a : ∀ i, Level i) :
      average (uniformWeight n) (fun b => (0 : ℝ) + (0 + 1 * outcome b - 0) ^ 2) = 1 :=
    by simpa only [zero_add, one_mul, sub_zero] using outcome_second_moment n
  have cv :
      (fun (_a : ∀ i, Level i) => average (uniformWeight n)
        (fun b => (0 : ℝ) + (0 + 1 * outcome b - 0) ^ 2)) = fun _ => 1 := funext v
  refine ⟨p, positive, normalized, ?_⟩
  dsimp only at strict ⊢
  rw [cv] at strict
  simpa only [zero_add, one_mul] using strict

end NPAdjustment.JointParity

#print axioms NPAdjustment.JointParity.omitted_report_moment_zero
#print axioms NPAdjustment.JointParity.retained_cell_moments
#print axioms NPAdjustment.JointParity.strict_report_variance
