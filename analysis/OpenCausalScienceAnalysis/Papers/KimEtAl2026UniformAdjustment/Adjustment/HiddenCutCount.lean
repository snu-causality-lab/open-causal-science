import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.TerminalSemantics

/-!
# Maximal valid adjustment sets for one treatment

For the single-treatment case of Proposition 23 in arXiv:2612.33308v1, suppose the
outcome descends from the treatment and a valid adjustment set exists. There is at
most one maximal valid set when there are no hidden vertices and at most `2^(h-1)`
when there are `h ≥ 1` hidden vertices. Both cases use truncated subtraction in Lean.

Every maximal valid set is the available set of a hidden cut (Lemma 19,
`valid_containing_iff_hidden_cut`, with `available_valid_in_dag`).  If the baseline component
of the outcome contains a hidden vertex `u₀`, a hidden cut is determined by its values on the
other hidden vertices, which gives at most `2^(h-1)` cuts.  Otherwise the cut with only the
outcome on side one makes every allowed vertex available (the per-vertex edges avoid the
outcome, `added_edges_avoid_outcome`), so that set is the unique maximal valid set.

-/

namespace NPAdjustment.TerminalSemantics

open CtfLean.BowDownward (Rel Ancestor)
open NPAdjustment.HiddenTerminalCuts
open NPAdjustment.DagAdjustmentCompletion
open NPAdjustment.RestrictedBackdoorProjection (Forbidden CausalNode Backdoor)

variable {V : Type}

/-- A valid adjustment set that no other valid set strictly contains. -/
def MaximalValid (e : Rel V) (a y : V) (obs : V → Prop) (z : V → Prop) : Prop :=
  Valid (Backdoor e a y) a y (Allowed e a y obs) z ∧
    ∀ z', Valid (Backdoor e a y) a y (Allowed e a y obs) z' → Subset z z' → z' = z

/-- Lemma 19, last sentence for one treatment: every maximal valid set is the set of a hidden cut. -/
theorem maximal_valid_eq_available {e : Rel V} {a y : V} {obs : V → Prop}
    (irrefl : ∀ v, ¬ e v v) (different : a ≠ y) (causal : Ancestor e a y)
    {z : V → Prop} (maximal : MaximalValid e a y obs z) :
    ∃ cut, (terminalProblem e a y obs).hiddenCut cut ∧
      z = (terminalProblem e a y obs).available cut := by
  obtain ⟨cut, isCut, contained⟩ := ((terminalProblem e a y obs).valid_containing_iff_hidden_cut
    (terminal_feasibility e a y obs irrefl different causal) maximal.1.1).mp
      ⟨z, maximal.1, fun _ h => h⟩
  exact ⟨cut, isCut, (maximal.2 _ (available_valid_in_dag e a y obs irrefl different causal isCut)
    contained).symm⟩

/-- With a valid set, the baseline does not join the treatment and the outcome. -/
theorem baseline_not_joint {e : Rel V} {a y : V} {obs : V → Prop}
    (irrefl : ∀ v, ¬ e v v) (different : a ≠ y) (causal : Ancestor e a y)
    (exists_valid : ∃ z, Valid (Backdoor e a y) a y (Allowed e a y obs) z) :
    ¬ (terminalProblem e a y obs).baseline (terminalProblem e a y obs).outcome
      (terminalProblem e a y obs).treatment := by
  intro edge
  obtain ⟨z, hz⟩ := exists_valid
  have feasible := terminal_feasibility e a y obs irrefl different causal (fun _ => False)
    (fun _ h => h.elim)
  exact (feasible.mp ⟨z, hz, fun _ h => h.elim⟩) (.step .refl (.inl (.inl edge)))

/-- **Proposition 23, upper bound for one treatment.** If a valid adjustment set exists, there are
at most `2^(h-1)` maximal valid sets, `h` the number of hidden vertices (at most one when
`h = 0`). -/
theorem maximal_valid_encard_le [Fintype V] [DecidableEq V] {e : Rel V} {a y : V}
    {obs : V → Prop} [DecidablePred obs]
    (irrefl : ∀ v, ¬ e v v) (different : a ≠ y) (causal : Ancestor e a y) (obsY : obs y)
    (exists_valid : ∃ z, Valid (Backdoor e a y) a y (Allowed e a y obs) z) :
    {z : V → Prop | MaximalValid e a y obs z}.encard ≤
      ((2 ^ (Fintype.card {v // ¬ obs v} - 1) : ℕ) : ℕ∞) := by
  have cover : {z : V → Prop | MaximalValid e a y obs z} ⊆
      (terminalProblem e a y obs).available '' {cut | (terminalProblem e a y obs).hiddenCut cut} := by
    intro z hz
    obtain ⟨cut, isCut, same⟩ := maximal_valid_eq_available irrefl different causal hz
    exact ⟨cut, isCut, same.symm⟩
  by_cases attached : ∃ u : {v // ¬ obs v}, (terminalProblem e a y obs).baseline ⟨u.val, .inl u.property⟩ (terminalProblem e a y obs).outcome
  · obtain ⟨u₀, link⟩ := attached
    let restrict : (Term obs a y → Bool) → {u : {v // ¬ obs v} // u ≠ u₀} → Bool :=
      fun cut u => cut ⟨u.val.val, .inl u.val.property⟩
    have injective : Set.InjOn restrict {cut | (terminalProblem e a y obs).hiddenCut cut} := by
      intro c₁ h₁ c₂ h₂ same
      funext t
      by_cases isY : t = (terminalProblem e a y obs).outcome
      · rw [isY, h₁.2.1, h₂.2.1]
      by_cases isA : t = (terminalProblem e a y obs).treatment
      · rw [isA, h₁.1, h₂.1]
      by_cases isU : t = ⟨u₀.val, .inl u₀.property⟩
      · rw [isU, h₁.2.2 link, h₂.2.2 link, h₁.2.1, h₂.2.1]
      have hidden : ¬ obs t.val := by
        rcases t.property with h | h | h
        · exact h
        · exact (isA (Subtype.ext h)).elim
        · exact (isY (Subtype.ext h)).elim
      exact congrFun same ⟨⟨t.val, hidden⟩, fun e => isU (Subtype.ext
        (show t.val = u₀.val from congrArg Subtype.val e))⟩
    have small : Fintype.card {u : {v // ¬ obs v} // u ≠ u₀} < Fintype.card {v // ¬ obs v} :=
      Fintype.card_subtype_lt (fun h => h rfl)
    calc {z : V → Prop | MaximalValid e a y obs z}.encard
        ≤ ((terminalProblem e a y obs).available '' {cut | (terminalProblem e a y obs).hiddenCut cut}).encard := Set.encard_le_encard cover
      _ ≤ {cut | (terminalProblem e a y obs).hiddenCut cut}.encard := Set.encard_image_le _ _
      _ = (restrict '' {cut | (terminalProblem e a y obs).hiddenCut cut}).encard := injective.encard_image.symm
      _ ≤ (Set.univ : Set ({u : {v // ¬ obs v} // u ≠ u₀} → Bool)).encard :=
        Set.encard_le_encard (Set.subset_univ _)
      _ = ((2 ^ Fintype.card {u : {v // ¬ obs v} // u ≠ u₀} : ℕ) : ℕ∞) := by
        rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_bool]
      _ ≤ ((2 ^ (Fintype.card {v // ¬ obs v} - 1) : ℕ) : ℕ∞) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
  · have noLink : ∀ u : {v // ¬ obs v}, ¬ (terminalProblem e a y obs).baseline ⟨u.val, .inl u.property⟩ (terminalProblem e a y obs).outcome :=
      fun u h => attached ⟨u, h⟩
    have noJoint := baseline_not_joint irrefl different causal exists_valid
    let only : Term obs a y → Bool := fun t => decide (t.val = y)
    have hiddenOf : ∀ t : Term obs a y, t.val ≠ y → t.val ≠ a → ¬ obs t.val := by
      intro t hy ha
      rcases t.property with h | h | h
      · exact h
      · exact (ha h).elim
      · exact (hy h).elim
    have toOutcome : ∀ t : Term obs a y, t.val ≠ y → ¬ (terminalProblem e a y obs).baseline t (terminalProblem e a y obs).outcome := by
      intro t hy edge
      by_cases ha : t.val = a
      · have same : t = (terminalProblem e a y obs).treatment := Subtype.ext ha
        rw [same] at edge
        exact noJoint (Reach.reverse edge)
      · exact noLink ⟨t.val, hiddenOf t hy ha⟩ edge
    have onlyCut : (terminalProblem e a y obs).hiddenCut only := by
      refine ⟨decide_eq_false different, decide_eq_true rfl, ?_⟩
      intro s t edge
      by_cases hs : s.val = y
      · by_cases ht : t.val = y
        · simp [only, hs, ht]
        · have same : s = (terminalProblem e a y obs).outcome := Subtype.ext hs
          rw [same] at edge
          exact (toOutcome t ht (Reach.reverse edge)).elim
      · by_cases ht : t.val = y
        · have same : t = (terminalProblem e a y obs).outcome := Subtype.ext ht
          rw [same] at edge
          exact (toOutcome s hs edge).elim
        · simp [only, hs, ht]
    have everyAvailable : Subset (Allowed e a y obs) ((terminalProblem e a y obs).available only) := by
      intro q hq
      refine ⟨hq, ?_⟩
      intro s t edge
      obtain ⟨hs, ht⟩ := added_edges_avoid_outcome obsY different hq edge
      have hs' : s.val ≠ y := fun h => hs (Subtype.ext h)
      have ht' : t.val ≠ y := fun h => ht (Subtype.ext h)
      simp [only, hs', ht']
    have single : {z : V → Prop | MaximalValid e a y obs z} ⊆ {(terminalProblem e a y obs).available only} := by
      intro z hz
      exact (hz.2 _ (available_valid_in_dag e a y obs irrefl different causal onlyCut)
        (fun _ h => everyAvailable (hz.1.1 h))).symm
    calc {z : V → Prop | MaximalValid e a y obs z}.encard
        ≤ ({(terminalProblem e a y obs).available only} : Set (V → Prop)).encard := Set.encard_le_encard single
      _ = 1 := Set.encard_singleton _
      _ ≤ ((2 ^ (Fintype.card {v // ¬ obs v} - 1) : ℕ) : ℕ∞) := by
        exact_mod_cast Nat.one_le_two_pow

#print axioms maximal_valid_encard_le

end NPAdjustment.TerminalSemantics
