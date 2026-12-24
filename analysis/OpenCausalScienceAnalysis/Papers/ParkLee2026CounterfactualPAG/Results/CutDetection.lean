import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutSuccess

/-!
# CUT-REDUCE, lines 8–13

A table entry for a directed edge requires one and the same completion
to witness both reachability and orientation. Outside a bucket, incoming
parents are shared across the special completions. Comparing only with
the selected representative then suffices.
-/

namespace Mec.CtfMec.CutDetection

open Mec.CtfMec.CutSuccess

variable {n : ℕ} {I B D : Type} {X : Fin n → Type}

abbrev Visible (n : ℕ) := Fin n → Fin n → Prop

def marked (q : Query I B X) (s : Plan q) (H : D → Parents n) (i : I) : Prop :=
  ∃ d, Live q s (H d) i

def oriented (q : Query I B X) (s : Plan q) (H : D → Parents n) (i : I) (p : Fin n) : Prop :=
  ∃ d, Live q s (H d) i ∧ p ∈ H d (q.owner i)

def External (q : Query I B X) (H : D → Parents n) (w p : Fin n) : Prop :=
  q.bucket p ≠ q.bucket w ∧ ∃ d, p ∈ H d w

def Line8 (q : Query I B X) (s : Plan q) (H : D → Parents n) : Prop :=
  ∃ i p, oriented q s H i p ∧ q.bucket p = q.bucket (q.owner i) ∧ ∃ a, s i p = .inl a

def Line11 (q : Query I B X) (s : Plan q) (H : D → Parents n) (vis : Visible n) : Prop :=
  ∃ i p, marked q s H i ∧ External q H (q.owner i) p ∧ ¬ vis p (q.owner i) ∧
    ∃ a, s i p = .inl a

def Line12 (q : Query I B X) (s : Plan q) (H : D → Parents n) : Prop :=
  ∃ i r p, marked q s H i ∧ q.pick (q.bucket (q.owner i)) = some r ∧
    External q H (q.owner i) p ∧ kind (s i p) ≠ kind (s r p)

def Failed (q : Query I B X) (s : Plan q) (H : D → Parents n) (vis : Visible n) : Prop :=
  Line8 q s H ∨ Line11 q s H vis ∨ Line12 q s H

def First (q : Query I B X) (s : Plan q) (H : D → Parents n) (vis : Visible n) : Prop :=
  ∃ d i p, Live q s (H d) i ∧ p ∈ H d (q.owner i) ∧ ¬ vis p (q.owner i) ∧
    ∃ a, s i p = .inl a

def Second (q : Query I B X) (s : Plan q) (H : D → Parents n) : Prop :=
  ∃ d i j p, Live q s (H d) i ∧ Live q s (H d) j ∧
    q.bucket (q.owner i) = q.bucket (q.owner j) ∧ q.bucket p ≠ q.bucket (q.owner i) ∧
    p ∈ H d (q.owner i) ∧ p ∈ H d (q.owner j) ∧ kind (s i p) ≠ kind (s j p)

/-- Line 1 and the graph properties of the chosen completions.
No reachability or agreement of arbitrary pairs is assumed. -/
structure Setup (q : Query I B X) (s : Plan q) (H : D → Parents n)
    (vis : Visible n) : Prop where
  start : ∀ i, q.queried i → Chosen q (q.owner i)
  owner_pick : ∀ b r, q.pick b = some r → q.bucket (q.owner r) = b
  live_pick : ∀ d b r, q.pick b = some r → Live q s (H d) r
  visit : ∀ d b r, q.pick b = some r → ∀ p, p ∈ H d (q.owner r) →
    q.bucket p ≠ b → kind (s r p) = none → Chosen q p
  common : ∀ d e w r p, q.bucket w = q.bucket r → p ∈ H d w →
    q.bucket p ≠ q.bucket w → p ∈ H e r
  invisible : ∀ d w p, p ∈ H d w → q.bucket p = q.bucket w → ¬ vis p w

variable {q : Query I B X} {s : Plan q} {H : D → Parents n} {vis : Visible n}

theorem Setup.external_parent (ok : Setup q s H vis) {w p : Fin n}
    (h : External q H w p) (d : D) : p ∈ H d w := by
  obtain ⟨different, e, hp⟩ := h
  exact ok.common e d w w p rfl hp different

theorem Setup.first_iff (ok : Setup q s H vis) :
    First q s H vis ↔ Line8 q s H ∨ Line11 q s H vis := by
  constructor
  · rintro ⟨d, i, p, hi, hp, inv, lit⟩
    by_cases e : q.bucket p = q.bucket (q.owner i)
    · exact Or.inl ⟨i, p, ⟨d, hi, hp⟩, e, lit⟩
    · exact Or.inr ⟨i, p, ⟨d, hi⟩, ⟨e, d, hp⟩, inv, lit⟩
  · rintro (⟨i, p, ⟨d, hi, hp⟩, e, lit⟩ | ⟨i, p, ⟨d, hi⟩, ext, inv, lit⟩)
    · exact ⟨d, i, p, hi, hp, ok.invisible d _ _ hp e, lit⟩
    · exact ⟨d, i, p, hi, ok.external_parent ext d, inv, lit⟩

theorem Setup.second_of_line12 (ok : Setup q s H vis) (bad : Line12 q s H) :
    Second q s H := by
  obtain ⟨i, r, p, ⟨d, hi⟩, pick, ext, ne⟩ := bad
  have same := (ok.owner_pick _ _ pick).symm
  have hp := ok.external_parent ext d
  exact ⟨d, i, r, p, hi, ok.live_pick d _ _ pick, same, ext.1, hp,
    ok.common d d _ _ p same hp ext.1, ne⟩

/-- A single comparison to the selected response suffices once the
user's bucket has been visited. -/
theorem agrees_pick (pass : ¬ Line12 q s H) {d : D} {i r : I} {p : Fin n}
    (hi : Live q s (H d) i) (pick : q.pick (q.bucket (q.owner i)) = some r)
    (hp : p ∈ H d (q.owner i)) (different : q.bucket p ≠ q.bucket (q.owner i)) :
    kind (s i p) = kind (s r p) := by
  by_contra ne
  exact pass ⟨i, r, p, ⟨d, hi⟩, pick, ⟨different, d, hp⟩, ne⟩

/-- Follow the live derivation. A previously unvisited bucket cannot
first be entered through a supplied outside value if line 12 passes. -/
theorem Setup.chosen_of_pass (ok : Setup q s H vis) (pass : ¬ Line12 q s H)
    {d : D} {i : I} (hi : Live q s (H d) i) : Chosen q (q.owner i) := by
  induction hi with
  | root h => exact ok.start _ h
  | @supply i p j h hp slot ih =>
    rw [j.property]
    obtain ⟨r, pick⟩ := ih
    by_cases same : q.bucket p = q.bucket (q.owner i)
    · refine ⟨r, ?_⟩
      rw [same]
      exact pick
    · have eq := agrees_pick pass h pick hp same
      have hr := ok.common d d _ _ p (ok.owner_pick _ _ pick).symm hp same
      apply ok.visit d _ _ pick p hr same
      rw [← eq, slot]
      rfl

theorem Setup.second_iff (ok : Setup q s H vis) :
    Second q s H ↔ Line12 q s H := by
  refine ⟨?_, ok.second_of_line12⟩
  rintro ⟨d, i, j, p, hi, hj, same, ext, hp, hp', ne⟩
  by_contra pass
  obtain ⟨r, pick⟩ := ok.chosen_of_pass pass hi
  have pick' : q.pick (q.bucket (q.owner j)) = some r := by
    rw [← same]
    exact pick
  have ext' : q.bucket p ≠ q.bucket (q.owner j) := by
    rw [← same]
    exact ext
  exact ne ((agrees_pick pass hi pick hp ext).trans (agrees_pick pass hj pick' hp' ext').symm)

theorem Setup.failed_iff (ok : Setup q s H vis) :
    Failed q s H vis ↔ First q s H vis ∨ Second q s H := by
  simp only [Failed, ok.first_iff, ok.second_iff, or_assoc]

/-- Success in every completion, in the format required by
`CutSuccess.Success.probability`. -/
theorem Setup.success (ok : Setup q s H vis) (pass : ¬ Failed q s H vis) (d : D) :
    Success q s (H d) := by
  refine ⟨ok.start, ok.owner_pick, ok.live_pick d, ok.visit d, ok.common d d, ?_, ?_⟩
  · intro i hi p hp same
    cases h : s i p with
    | inl a => exact (pass (.inl ⟨i, p, ⟨d, hi, hp⟩, same, a, h⟩)).elim
    | inr _ => rfl
  · intro i j hi hj same p hp ext
    by_contra ne
    have second : Second q s H :=
      ⟨d, i, j, p, hi, hj, same, ext, hp, ok.common d d _ _ p same hp ext, ne⟩
    exact pass (ok.failed_iff.mpr (.inr second))

end Mec.CtfMec.CutDetection
#print axioms Mec.CtfMec.CutDetection.Setup.external_parent
#print axioms Mec.CtfMec.CutDetection.Setup.first_iff
#print axioms Mec.CtfMec.CutDetection.Setup.second_of_line12
#print axioms Mec.CtfMec.CutDetection.agrees_pick
#print axioms Mec.CtfMec.CutDetection.Setup.chosen_of_pass
#print axioms Mec.CtfMec.CutDetection.Setup.second_iff
#print axioms Mec.CtfMec.CutDetection.Setup.failed_iff
#print axioms Mec.CtfMec.CutDetection.Setup.success
