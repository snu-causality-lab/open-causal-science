module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Length interventions in reward-model comparisons

Kim, Oh and Lee, *Mitigating Length Bias in RLHF through a Causal Lens*,
AAAI 2026, DOI 10.1609/aaai.v40i21.38806. Proceedings PDF SHA-256
`f12dd2326decd23ea66d21184eea1015c2df1adbc1912153154dd3254117b2a6`.

At a fixed prompt, the score is a function of content and length (§3).
The two kinds of single-response edit and the strict majority in §4.2 are
represented explicitly. Exact content preservation is a hypothesis of this
model. In the paper, it is assessed with a classifier. This formalization
starts from a strict original ranking and counts an edited tie as zero reversals.

The proofs concern idealized score differences and intervention coverage.
The paper's classifier and the behavior of trained models are empirical matters.
-/

@[expose] public section

namespace OpenCausalScienceAnalysis.Papers.KimOhLee2026.RLHFLengthBias

variable {Content Length : Type}

/-- At a fixed prompt, the two coordinates of a response in the idealized model. -/
structure Response (Content Length : Type) where
  content : Content
  length : Length

/-- Each edit intervenes on one response's length and preserves its content. -/
inductive LengthEdit (Length : Type) where
  | left (newLength : Length)
  | right (newLength : Length)

def editedGap (score : Response Content Length → ℝ) (a b : Response Content Length) :
    LengthEdit Length → ℝ
  | .left l => score ⟨a.content, l⟩ - score b
  | .right l => score a - score ⟨b.content, l⟩

noncomputable def strictReversalCount (score : Response Content Length → ℝ)
    (a b : Response Content Length)
    (edits : List (LengthEdit Length)) : ℕ :=
  edits.countP fun edit => decide (editedGap score a b edit < 0)

def LengthInvariant (score : Response Content Length → ℝ) : Prop :=
  ∀ (c : Content) (l l' : Length), score ⟨c, l⟩ = score ⟨c, l'⟩

/-- A strict reversal witnesses a controlled length effect on the edited score. -/
theorem reversal_witnesses_score_change
    (score : Response Content Length → ℝ) (a b : Response Content Length)
    (edit : LengthEdit Length) (original : score b < score a)
    (reversed : editedGap score a b edit < 0) :
    match edit with
    | .left l => score ⟨a.content, l⟩ < score a
    | .right l => score b < score ⟨b.content, l⟩ := by
  cases edit <;> simp only [editedGap] at reversed ⊢ <;> linarith

theorem length_invariant_implies_no_reversals
    (score : Response Content Length → ℝ) (a b : Response Content Length)
    (edits : List (LengthEdit Length))
    (original : score b < score a) (invariant : LengthInvariant score) :
    strictReversalCount score a b edits = 0 := by
  induction edits with
  | nil => rfl
  | cons e rest ih =>
      have gap : editedGap score a b e = score a - score b := by
        cases e <;> simp only [editedGap]
        · rw [invariant a.content _ a.length]
        · rw [invariant b.content _ b.length]
      have positive : 0 < score a - score b := sub_pos.mpr original
      have nonnegative : ¬editedGap score a b e < 0 := by linarith
      simpa [strictReversalCount, nonnegative] using ih

/-- A strict majority of reversals refutes invariance. In §4.2 the list
has K edits per response, so the test is equivalent to more than K reversals. -/
theorem majority_flag_refutes_length_invariance
    (score : Response Content Length → ℝ) (a b : Response Content Length)
    (edits : List (LengthEdit Length)) (original : score b < score a)
    (flagged : edits.length < 2 * strictReversalCount score a b edits) :
    ¬LengthInvariant score := by
  intro invariant
  rw [length_invariant_implies_no_reversals score a b edits original invariant] at flagged
  omega

def addLengthTerm (score : Response Content Length → ℝ) (g : Length → ℝ)
    (r : Response Content Length) : ℝ :=
  score r + g r.length

/-- Exact same-length preference pairs preserve every score difference under any additive
length effect. Hence a Bradley–Terry loss on only such pairs cannot distinguish these scores. -/
theorem fixed_length_training_gap_unchanged
    (score : Response Content Length → ℝ) (g : Length → ℝ)
    (a b : Response Content Length) (same : a.length = b.length) :
    addLengthTerm score g a - addLengthTerm score g b = score a - score b := by
  unfold addLengthTerm
  rw [same]
  ring

noncomputable def exampleScore (r : Response Bool Bool) : ℝ :=
  (if r.content then 2 else 0) + (if r.length then 1 else 0)

/-- Every single-response length edit still ranks the better content first in this pair.
The controlled length effect on the score is 1, so zero reversals do not certify invariance. -/
theorem no_reversals_can_hide_a_length_effect :
    (∀ edit : LengthEdit Bool, 0 < editedGap exampleScore ⟨true, true⟩ ⟨false, false⟩ edit) ∧
    exampleScore ⟨true, true⟩ - exampleScore ⟨true, false⟩ = 1 ∧
    ¬LengthInvariant exampleScore := by
  refine ⟨?_, by norm_num [exampleScore], ?_⟩
  · intro edit
    cases edit with
    | left l => cases l <;> norm_num [editedGap, exampleScore]
    | right l => cases l <;> norm_num [editedGap, exampleScore]
  · intro invariant
    have h := invariant true true false
    norm_num [exampleScore] at h

/-- Under bin-level control, two responses of the same content in the same bin can
still get different scores. Here the two distinct lengths share a bin. -/
theorem bin_membership_does_not_equalize_scores :
    ∃ (bin : Bool → Unit) (a b : Response Bool Bool),
      bin a.length = bin b.length ∧ a.content = b.content ∧ exampleScore a ≠ exampleScore b := by
  refine ⟨fun _ => (), ⟨true, true⟩, ⟨true, false⟩, rfl, rfl, ?_⟩
  norm_num [exampleScore]

/-!
## Fixed-length supervision and the strength of the diagnostic

AAAI §2 uses a Bradley–Terry logistic loss. Section 4.3 describes a ranking
across an original response and two edits. Appendix E of arXiv:2511.12573v1
prints a bound comparing the sigmoid of a signed length gap with that of a
signed content gap for every distinct content and length. The pointwise
consequence is examined under exact content preservation.
-/

noncomputable def sigmoid (gap : ℝ) : ℝ :=
  (1 + Real.exp (-gap))⁻¹

theorem sigmoid_strictMono : StrictMono sigmoid := by
  intro a b order
  have expOrder : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
  apply inv_strictAnti₀ (by have := Real.exp_pos (-b); linarith)
  linarith

/-- The data loss is unchanged for any loss on gaps, including the logistic
loss `fun gap => -Real.log (sigmoid gap)` with the preferred response first. -/
theorem same_length_dataset_loss_unchanged
    (score : Response Content Length → ℝ) (g : Length → ℝ) (gapLoss : ℝ → ℝ)
    (pairs : List (Response Content Length × Response Content Length))
    (sameLength : ∀ pair ∈ pairs, pair.1.length = pair.2.length) :
    (pairs.map fun p => gapLoss (addLengthTerm score g p.1 - addLengthTerm score g p.2)).sum =
      (pairs.map fun p => gapLoss (score p.1 - score p.2)).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair member
  exact congrArg gapLoss (fixed_length_training_gap_unchanged score g _ _ (sameLength pair member))

/-- A flip requires the edited score change to exceed the original strict margin. -/
theorem left_flip_iff_margin_exceeded
    (score : Response Content Length → ℝ) (a b : Response Content Length) (l : Length) :
    editedGap score a b (.left l) < 0 ↔
      score a - score b < score a - score ⟨a.content, l⟩ := by
  unfold editedGap
  constructor <;> intro h <;> linarith

/-- A content filter can be used with a quantitative drift bound. If
changing the edited content back to its original value could raise the
score by at most the original preference margin, the strict edit reversal
still implies a nonzero controlled length effect. -/
theorem reversal_survives_bounded_content_drift
    (score : Response Content Length → ℝ) (a b edited : Response Content Length)
    (error : ℝ) (margin : error ≤ score a - score b) (reversed : score edited < score b)
    (drift : score ⟨a.content, edited.length⟩ - score edited ≤ error) :
    score ⟨a.content, edited.length⟩ < score a := by
  linarith

noncomputable def signedGapScore (r : Response (Fin 3) Bool) : ℝ :=
  (r.content.val : ℝ) + if r.length then 3 else 0

/-- Two exact same-length preferences as in §4.3 can both hold while the
length change at fixed content changes the score. The third inequality
compares responses from the two groups across lengths. -/
theorem matched_length_labels_allow_length_effect :
    signedGapScore ⟨0, true⟩ < signedGapScore ⟨1, true⟩ ∧
    signedGapScore ⟨1, false⟩ < signedGapScore ⟨2, false⟩ ∧
    signedGapScore ⟨1, true⟩ > signedGapScore ⟨2, false⟩ ∧
    signedGapScore ⟨1, true⟩ - signedGapScore ⟨1, false⟩ = 3 := by
  norm_num [signedGapScore]

noncomputable def contentScore (r : Response Bool Bool) : ℝ := if r.content then 1 else 0
noncomputable def lengthScore (r : Response Bool Bool) : ℝ := if r.length then 1 else 0

/-- The diagonal observational law (content equals length) cannot identify the
score effect of length, even with exact scores at both observed types. -/
theorem observational_scores_do_not_identify_length_effect :
    (∀ b, contentScore ⟨b, b⟩ = lengthScore ⟨b, b⟩) ∧
    LengthInvariant contentScore ∧ ¬ LengthInvariant lengthScore := by
  refine ⟨fun _ => rfl, fun _ _ _ => rfl, ?_⟩
  intro invariant
  have h := invariant true true false
  norm_num [lengthScore] at h

/-!
## Marginal and paired interventions

Appendix D of arXiv:2511.12573v1 motivates a joint counterfactual comparison.
When a renderer has a latent bit in addition to its recorded content and
length, separate length interventions can agree in distribution across two
models while their unit-level comparisons differ. These models examine
the need for exact shared rendering conditions when claiming a paired
counterfactual from single-regime outcomes.
-/

def preservingRender (unitBit _length : Bool) : Bool := unitBit
def switchingRender (unitBit length : Bool) : Bool := xor unitBit length

def marginalCount (render : Bool → Bool → Bool) (length value : Bool) : ℕ :=
  [false, true].countP fun unitBit => decide (render unitBit length = value)

def pairedFlipCount (render : Bool → Bool → Bool) : ℕ :=
  [false, true].countP fun unitBit => decide (render unitBit false ≠ render unitBit true)

/-- With a fair latent bit, all single-regime outcome laws coincide. The
paired flip rate is zero in the first model and one in the second. -/
theorem matching_intervention_laws_allow_different_pair_laws :
    (∀ l v, marginalCount preservingRender l v = 1 ∧ marginalCount switchingRender l v = 1) ∧
    pairedFlipCount preservingRender = 0 ∧ pairedFlipCount switchingRender = 2 := by
  refine ⟨?_, by decide, by decide⟩
  intro l v
  cases l <;> cases v <;> decide

/-- A pointwise implication of the printed Appendix E inequality with an
exact semantic edit. Contents range over ordered assignments to its variables. -/
def SignedContentDominance (score : Response Content Length → ℝ) : Prop :=
  ∀ ⦃c c' : Content⦄ ⦃l l' : Length⦄, c ≠ c' → l ≠ l' →
    sigmoid (score ⟨c, l⟩ - score ⟨c, l'⟩) ≤ sigmoid (score ⟨c, l⟩ - score ⟨c', l⟩)

/-- With length invariance, the signed bound for both content orders forces
equal scores for all contents. Restricting to the preferred-to-dispreferred
orientation permits a strict content preference. -/
theorem signed_bound_and_length_invariance_force_constant_content [Nontrivial Length]
    (score : Response Content Length → ℝ) (invariant : LengthInvariant score)
    (dominates : SignedContentDominance score) (c c' : Content) (l : Length) :
    score ⟨c, l⟩ = score ⟨c', l⟩ := by
  by_cases equal : c = c'
  · rw [equal]
  obtain ⟨l', different⟩ := exists_ne l
  have forward := sigmoid_strictMono.le_iff_le.mp
    (dominates (l := l) (l' := l') equal (Ne.symm different))
  have backward := sigmoid_strictMono.le_iff_le.mp
    (dominates (l := l) (l' := l') (Ne.symm equal) (Ne.symm different))
  linarith [invariant c l l', invariant c' l l']

/-- Under length invariance the inequality holds when the first content has
at least as high a model score as the second at their common length. -/
theorem content_bound_for_ordered_pairs (score : Response Content Length → ℝ)
    (invariant : LengthInvariant score) {c c' : Content} {l l' : Length}
    (ordered : score ⟨c', l⟩ ≤ score ⟨c, l⟩) :
    sigmoid (score ⟨c, l⟩ - score ⟨c, l'⟩) ≤ sigmoid (score ⟨c, l⟩ - score ⟨c', l⟩) := by
  apply sigmoid_strictMono.monotone
  linarith [invariant c l l']

end OpenCausalScienceAnalysis.Papers.KimOhLee2026.RLHFLengthBias

end
