import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointBackdoorSeparation
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointOutcomeBoundary

/-! The two proper-back-door graph descriptions agree on every edge. -/

namespace NPAdjustment.JointBackdoorAdapter

open CtfLean.BowDownward CtfLean.MSeparation
open NPAdjustment.ConditionII (SafeVertex)
open NPAdjustment.JointOutcomeBoundary (properBackdoor roots allowed)

variable {V : Type} {g : Diagram V} {A : V → Prop} {y : V}

theorem properBackdoor_eq_cut (g : Diagram V) (A : V → Prop) (y : V) :
    properBackdoor g A y = JointBackdoorSeparation.cut g A (roots g A y) := by
  have eq :
      JointGraph.Backdoor g.directed A y =
        (fun x v => g.directed x v ∧ ¬ (A x ∧ roots g A y v)) := by
    funext x v
    apply propext
    constructor
    · rintro ⟨edge, notDeleted⟩
      refine ⟨edge, ?_⟩
      rintro ⟨ha, outside, a, u, _, _, _, _, tail⟩
      exact notDeleted ⟨ha, outside, tail⟩
    · rintro ⟨edge, notDeleted⟩
      refine ⟨edge, ?_⟩
      rintro ⟨ha, outside, tail⟩
      exact notDeleted ⟨ha, outside, x, v, ha, edge, outside, .refl _, tail⟩
  unfold JointOutcomeBoundary.properBackdoor JointCanonicalAdjustment.properBackdoor
    JointBackdoorSeparation.cut
  rw [eq]

theorem allowed_safe {v : V} (ok : allowed g A y v) : SafeVertex g (roots g A y) v :=
  fun w root reaches => ok (.inr ⟨w, root, reaches⟩)

theorem allowed_not_treatment {v : V} (ok : allowed g A y v) : ¬ A v :=
  fun hv => ok (.inl hv)

theorem treatment_separated_iff {Z : V → Prop} {q : V} (ok : allowed g A y q)
    (allowedZ : ∀ z, Z z → allowed g A y z) :
    (∀ a, A a → MSeparated g Z a q) ↔
      (∀ a, A a → MSeparated (properBackdoor g A y) Z a q) := by
  rw [properBackdoor_eq_cut]
  exact JointBackdoorSeparation.treatment_separation_iff (allowed_not_treatment ok)
    (allowed_safe ok) (fun z hz => allowed_safe (allowedZ z hz))

theorem outcome_separated_iff {Z : V → Prop} {q : V} (outcome : ¬ A y) (hq : ¬ A q)
    (includesTreatments : ∀ a, A a → Z a) :
    MSeparated g Z y q ↔ MSeparated (properBackdoor g A y) Z y q := by
  rw [properBackdoor_eq_cut]
  exact not_congr (JointBackdoorSeparation.conditioned_treatments_connection_iff
    includesTreatments outcome hq)

end NPAdjustment.JointBackdoorAdapter

#print axioms NPAdjustment.JointBackdoorAdapter.treatment_separated_iff
#print axioms NPAdjustment.JointBackdoorAdapter.outcome_separated_iff
