module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PEER feature alignment and Gaussian mutual information

Cho, Hwang and Lee, *PEER pressure: Model-to-Model Regularization for
Single Source Domain Generalization*, CVPR 2025, §4.1 (Eq. 2) and
§4.3, with Supplement §B.2 (Eq. 6). Main and supplement PDF SHA-256:
`60a2d19d0f809a3ff4e660c5feb340e2e9b05f083cffa5010911a0011ec4b758`,
`ed8b4508ef2d2a85d78e70dc68e38200663f8f59e6ec26292bb6dc38cc04575c`.

We use the population analogue of the printed cross-correlation objective
with diagonal cross-correlations and identity within-view covariances. MI
is represented by the Gaussian closed form. For independent Gaussian
coordinate pairs the mutual informations add. A pair with |ρ| < 1 is
realizable by using a standard normal X and Y = ρ X + sqrt(1 - ρ²) Z, with
Z an independent standard normal. See MIT 6.441, *Information Measures:
Mutual Information*, §2.3, “Bivariate Gaussian” example.

The comparison checks the ordering of two population objectives. The
paper's experimental claims concern learned representations and test accuracy.
-/

@[expose] public section

namespace OpenCausalScienceAnalysis.Papers.ChoEtAl2025.PEERPressure

/-- Scalar specialization of the diagonal term of supplement Eq. (6). -/
noncomputable def barlowDiagonal (ρ : ℝ) : ℝ := (1 - ρ) ^ 2

/-- Closed form for the mutual information between two standard Gaussians,
interpreted on the nonsingular domain `|ρ| < 1`. -/
noncomputable def gaussianMI (ρ : ℝ) : ℝ := -(Real.log (1 - ρ ^ 2)) / 2

/-- In a single Gaussian coordinate with nonnegative correlation, lower loss does
order pairs by higher mutual information. -/
theorem scalar_order_agrees_on_nonnegative_correlations
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hρσ : ρ < σ) (hσ : σ < 1) :
    barlowDiagonal σ < barlowDiagonal ρ ∧ gaussianMI ρ < gaussianMI σ := by
  have σpositive : 0 < σ := lt_of_le_of_lt hρ hρσ
  have hρ1 : ρ < 1 := lt_trans hρσ hσ
  have squares : ρ ^ 2 < σ ^ 2 := by nlinarith
  have σresidual : 0 < 1 - σ ^ 2 := by nlinarith
  have ρresidual : 0 < 1 - ρ ^ 2 := by nlinarith
  have residualOrder : 1 - σ ^ 2 < 1 - ρ ^ 2 := sub_lt_sub_left squares 1
  have logs : Real.log (1 - σ ^ 2) < Real.log (1 - ρ ^ 2) :=
    Real.strictMonoOn_log σresidual ρresidual residualOrder
  constructor
  · unfold barlowDiagonal
    nlinarith
  · unfold gaussianMI
    linarith

noncomputable def pairedBarlow (ρ σ : ℝ) : ℝ :=
  barlowDiagonal ρ + barlowDiagonal σ

noncomputable def pairedGaussianMI (ρ σ : ℝ) : ℝ :=
  gaussianMI ρ + gaussianMI σ

/-- Even with positive correlations and independent Gaussian coordinate pairs,
an improvement of the Barlow objective need not improve mutual information.
The balancing coefficient is immaterial because every off-diagonal term is zero. -/
theorem better_barlow_can_lower_gaussian_mi :
    pairedBarlow (3 / 5) (3 / 5) < pairedBarlow (9 / 10) (1 / 10) ∧
    pairedGaussianMI (3 / 5) (3 / 5) < pairedGaussianMI (9 / 10) (1 / 10) := by
  constructor
  · norm_num [pairedBarlow, barlowDiagonal]
  · have combine (ρ σ : ℝ) (hρ : 0 < 1 - ρ ^ 2) (hσ : 0 < 1 - σ ^ 2) :
        pairedGaussianMI ρ σ = -(Real.log ((1 - ρ ^ 2) * (1 - σ ^ 2))) / 2 := by
      unfold pairedGaussianMI gaussianMI
      rw [Real.log_mul (ne_of_gt hρ) (ne_of_gt hσ)]
      ring
    rw [combine _ _ (by norm_num) (by norm_num), combine _ _ (by norm_num) (by norm_num)]
    have logs :
        Real.log ((1 - ((9 : ℝ) / 10) ^ 2) * (1 - ((1 : ℝ) / 10) ^ 2)) <
        Real.log ((1 - ((3 : ℝ) / 5) ^ 2) * (1 - ((3 : ℝ) / 5) ^ 2)) :=
      Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)
    linarith

abbrev Input := Bool × Bool

def task (x : Input) : Bool := x.1
def proxy (x : Input) : Bool := x.2
def augment (x : Input) : Input := (x.2, xor x.1 x.2)

def uniformInputs : List Input :=
  [(false, false), (false, true), (true, false), (true, true)]

def pairCount (view : Input → Bool × Bool) (a b : Bool) : ℕ :=
  uniformInputs.countP fun x => decide (view x = (a, b))

/-- With the identity projection head, Eq. (2) can give independent features while
the clean/augmented assignment described in §4.3 gives identical fair features.
An additional label coordinate can be kept fixed by the augmentation. -/
theorem swapping_encoder_inputs_can_change_the_joint_law (a b : Bool) :
    pairCount (fun x => (task x, proxy (augment x))) a b = 1 ∧
    pairCount (fun x => (task (augment x), proxy x)) a b = (if a = b then 2 else 0) := by
  cases a <;> cases b <;> decide

/-!
## Parameter averaging and the finite-batch objectives

The snapshot history in PEER Algorithm 1 and Eq. (4) is indexed by update
time. We average each parameter coordinate, retaining repeated snapshots.
The finite-batch results refer to the positive pair over the full
denominator in Appendix B.2. They concern its numerical normalization.
-/

noncomputable def snapshotMean (history : List ℝ) : ℝ :=
  history.sum / history.length

theorem weighted_snapshotMean (history : List ℝ) :
    (history.length : ℝ) * snapshotMean history = history.sum := by
  rcases history with _ | ⟨head, tail⟩
  · simp [snapshotMean]
  · simp only [snapshotMean, List.length_cons]
    have positive : (0 : ℝ) < ((tail.length + 1 : ℕ) : ℝ) := by positivity
    field_simp

/-- Eq. (4), at any coordinate. Each new snapshot has weight 1/(n+1);
the preceding mean has the combined weight n/(n+1). -/
theorem append_snapshotMean (history : List ℝ) (next : ℝ) :
    snapshotMean (history ++ [next]) =
      ((history.length : ℝ) * snapshotMean history + next) / (history.length + 1) := by
  rw [weighted_snapshotMean]
  simp [snapshotMean]

/-- Two equal parameter vectors at different epochs contribute twice. -/
theorem snapshot_multiplicity_changes_mean :
    snapshotMean [0, 0, 3] = 1 ∧ snapshotMean [0, 3] = 3 / 2 := by
  norm_num [snapshotMean]

/-- Parameter averaging commutes with affine prediction on a shared input. -/
theorem snapshotMean_affine (history : List ℝ) (slope intercept : ℝ)
    (nonempty : history ≠ []) :
    snapshotMean (history.map fun x => slope * x + intercept) =
      slope * snapshotMean history + intercept := by
  have sumAffine (snapshots : List ℝ) :
      (snapshots.map fun x => slope * x + intercept).sum =
        slope * snapshots.sum + (snapshots.length : ℝ) * intercept := by
    induction snapshots with
    | nil => simp
    | cons h t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
      ring
  have card : (history.length : ℝ) ≠ 0 := by
    have hn : history.length ≠ 0 := by cases history <;> simp_all
    exact_mod_cast hn
  simp only [snapshotMean, sumAffine, List.length_map]
  field_simp

/-- Two equivalent two-layer linear networks give the identity, while their
parameter mean gives the zero predictor. Parameter-space averaging therefore
needs assumptions beyond agreement of the snapshot predictions. -/
theorem nonlinear_in_parameters_mean_can_lose_prediction :
    (∀ x : ℝ, (1 : ℝ) * (1 * x) = x ∧ (-1 : ℝ) * (-1 * x) = x) ∧
    snapshotMean [1, -1] * (snapshotMean [1, -1] * 1) ≠ (1 : ℝ) := by
  constructor
  · intro x
    ring_nf
    simp
  · norm_num [snapshotMean]

section FeatureDecorrelation

open scoped BigOperators

variable {Feature : Type} [Fintype Feature] [DecidableEq Feature]

/-- Supplement Eq. (6) as a function of its cross-correlation entries. -/
noncomputable def decorrelationLoss (M : Feature → Feature → ℝ) (weight : ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then (1 - M i j) ^ 2 else weight * (M i j) ^ 2

theorem decorrelationLoss_nonnegative (M : Feature → Feature → ℝ) {weight : ℝ}
    (nonneg : 0 ≤ weight) : 0 ≤ decorrelationLoss M weight := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact sq_nonneg _
  · exact mul_nonneg nonneg (sq_nonneg _)

theorem decorrelationLoss_zero_iff_identity (M : Feature → Feature → ℝ) {weight : ℝ}
    (pos : 0 < weight) :
    decorrelationLoss M weight = 0 ↔ ∀ i j, M i j = if i = j then 1 else 0 := by
  constructor
  · intro zero i j
    have nonneg (i j : Feature) :
        0 ≤ if i = j then (1 - M i j) ^ 2 else weight * (M i j) ^ 2 := by
      split_ifs
      · exact sq_nonneg _
      · exact mul_nonneg pos.le (sq_nonneg _)
    have rows := Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => nonneg i j)) |>.mp zero
    have eq := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nonneg i j)).mp
      (rows i (Finset.mem_univ i)) j (Finset.mem_univ j)
    by_cases diagonal : i = j
    · simp only [ite_eq_left diagonal, pow_two] at eq ⊢
      have h := (mul_eq_zero.mp eq).elim id id
      linarith
    · simp only [ite_eq_right diagonal, pow_two] at eq ⊢
      exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left pos.ne')).elim id id
  · intro identity
    unfold decorrelationLoss
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases diagonal : i = j <;> simp [identity, diagonal]

end FeatureDecorrelation

section InfoNCE

open scoped BigOperators

/-- Adding `log n` to the positive-pair log probability in Supplement Eq. (5)
gives the normalized contrastive score. Here `n` includes the positive candidate. -/
theorem inBatch_normalization {n : ℕ} (scores : Fin n → ℝ) (positive : Fin n)
    (nonempty : 0 < n) :
    Real.log ((n : ℝ) *
        (Real.exp (scores positive) / ∑ i, Real.exp (scores i))) =
      Real.log (n : ℝ) + Real.log (Real.exp (scores positive) / ∑ i, Real.exp (scores i)) := by
  have nd : (0 : ℝ) < n := by exact_mod_cast nonempty
  have den : 0 < ∑ i, Real.exp (scores i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨positive, Finset.mem_univ _⟩
  exact Real.log_mul nd.ne' (div_pos (Real.exp_pos _) den).ne'

/-- With constant similarities the printed per-batch log probability is
`-log n`. Adding `log n` gives zero, the normalized uninformative baseline. -/
theorem inBatch_uniform_score {n : ℕ} (s : ℝ) (positive : Fin n) :
    Real.log (Real.exp s / ∑ _i : Fin n, Real.exp s) = - Real.log (n : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_of_lt positive.isLt).ne'
  have he := (Real.exp_pos s).ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.log_div he (mul_ne_zero hn he), Real.log_mul hn he]
  ring

/-- Finite InfoNCE bound under the randomized-positive sampling model.
`base` is the batch law with every candidate drawn from the marginal law.
`ratio b i` is its density ratio when candidate `i` is drawn from the
conditional law instead. The right side is the KL divergence of the joint
law `base b * ratio b i / n` from the base batch law times the uniform
index law. In the usual sampling model the base draws the anchor and all
candidates independently from their marginals. Drawing the selected
candidate conditionally on the anchor makes this divergence their MI.
`prediction b` can be any strictly positive normalized classifier, including
the softmax in Eq. (5). Zero density ratios contribute zero by weight.
The displayed result is the normalized version with `log n` included. -/
theorem finite_InfoNCE_lower_bound {Batch Label : Type} [Fintype Batch]
    [Fintype Label] [Nonempty Label]
    (base : Batch → ℝ) (ratio prediction : Batch → Label → ℝ)
    (baseNonneg : ∀ b, 0 ≤ base b) (baseNormal : ∑ b, base b = 1)
    (ratioNonneg : ∀ b i, 0 ≤ ratio b i)
    (ratioNormal : ∀ i, ∑ b, base b * ratio b i = 1)
    (predPositive : ∀ b i, 0 < prediction b i)
    (predNormal : ∀ b, ∑ i, prediction b i = 1) :
    let n : ℝ := Fintype.card Label
    (∑ b, base b * ∑ i, (ratio b i / n) * Real.log (n * prediction b i)) ≤
      ∑ b, base b * ∑ i, (ratio b i / n) * Real.log (ratio b i) := by
  intro n
  have nPos : 0 < n := by
    change (0 : ℝ) < (Fintype.card Label : ℝ)
    exact_mod_cast Fintype.card_pos (α := Label)
  have reweightNormal : (∑ b, base b * ∑ i, ratio b i / n) = 1 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_div_assoc, ← Finset.sum_div, ratioNormal]
    simp [n, nsmul_eq_mul, Fintype.card_ne_zero]
  have termBound (b : Batch) (i : Label) :
      (ratio b i / n) * (Real.log (n * prediction b i) - Real.log (ratio b i)) ≤
        prediction b i - ratio b i / n := by
    by_cases hz : ratio b i = 0
    · simpa [hz] using (predPositive b i).le
    have ratioPos : 0 < ratio b i := lt_of_le_of_ne (ratioNonneg b i) (Ne.symm hz)
    have numeratorPos := mul_pos nPos (predPositive b i)
    calc
      _ = (ratio b i / n) * Real.log (n * prediction b i / ratio b i) := by
        rw [Real.log_div numeratorPos.ne' hz]
      _ ≤ (ratio b i / n) * (n * prediction b i / ratio b i - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos numeratorPos ratioPos))
          (div_nonneg ratioPos.le nPos.le)
      _ = _ := by field_simp
  have batchBound (b : Batch) :
      (∑ i, (ratio b i / n) * (Real.log (n * prediction b i) - Real.log (ratio b i))) ≤
        1 - ∑ i, ratio b i / n := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => termBound b i
    rwa [Finset.sum_sub_distrib, predNormal] at h
  have bound := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (batchBound b) (baseNonneg b)
  simp_rw [mul_sub, Finset.sum_sub_distrib] at bound
  rw [show (∑ b, base b * 1) = 1 by simpa using baseNormal, reweightNormal, sub_self] at bound
  simp_rw [mul_sub, Finset.sum_sub_distrib] at bound
  exact sub_nonpos.mp bound

end InfoNCE

end OpenCausalScienceAnalysis.Papers.ChoEtAl2025.PEERPressure

end
