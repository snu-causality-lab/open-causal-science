import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointConditionI
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointObservedVariance

/-! Conditions I and II imply uniform score comparison for the actual
finite treatment vector on a common observational model. -/

namespace NPAdjustment.JointSufficiency

open MeasureTheory
open CtfLean.BowDownward CtfLean.MSeparation
open OpenCausalScience.Probability Adjustment.GlobalMarkov
open NPAdjustment.GlobalMarkovLink (mask)
open NPAdjustment.ConditionII (Difference)
open NPAdjustment.JointObservedVariance NPAdjustment.JointVarianceMoves
open NPAdjustment.JointOutcomeBoundary NPAdjustment.JointAdjustmentCandidates
open NPAdjustment.JointGraphMoves NPAdjustment.JointConditionI

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {n : ℕ} {E : Fin n → Type*} [∀ i, MeasurableSpace (E i)]
  [∀ i, StandardBorelSpace (E i)] [∀ i, Nonempty (E i)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ∀ i, Ω → E i}

omit [StandardBorelSpace Ω] [∀ i, StandardBorelSpace (E i)] [∀ i, Nonempty (E i)] in
private theorem loss_at_equal {A : Fin n → Prop} [Fintype (Coords E (mask A))]
    {y : Ω → ℝ} {valid : (Fin n → Prop) → Prop}
    (domain : CommonMoments μ X A y valid) {D B : Fin n → Prop}
    (eq : D = B) (d : valid D) (b : valid B) (coeff : Coords E (mask A) → ℝ) :
    (domain.moments D d).loss coeff = (domain.moments B b).loss coeff := by
  subst B
  rfl

/-- The same observation law, action tuple, and contrast are used for all
four scores in the addition, deletion, addition comparison. -/
theorem score_le_of_comparisons {g h : Diagram (Fin n)} {A O Z : Fin n → Prop} {v : Fin n}
    [Fintype (Coords E (mask A))] {read : E v → ℝ}
    {validDesign : (Fin n → Prop) → Prop}
    (hX : ∀ i, Measurable (X i)) (hread : Measurable read)
    (markov : graphMarkov μ X hX g) (domain : CommonMoments μ X A (read ∘ X v) validDesign)
    (vA : ¬ A v) (noA : ∀ W, validDesign W → ∀ a, A a → ¬ W a)
    (noV : ∀ W, validDesign W → ¬ W v)
    (hZ : validDesign Z) (hO : validDesign O)
    (comparisons : let B := shared h A O Z
      apart g A (added h A O Z) Z ∧ validDesign (enlarged h A O Z) ∧ validDesign B ∧
        (∀ q, removed O Z q → MSeparated g (NPAdjustment.ConditionII.Union A B) v q) ∧
        apart g A (Difference O B) B)
    (coeff : Coords E (mask A) → ℝ) :
    (domain.moments O hO).loss coeff ≤ (domain.moments Z hZ).loss coeff := by
  classical
  let U := @NPAdjustment.ConditionII.Union (Fin n)
  let D := added h A O Z
  let P := enlarged h A O Z
  let B := shared h A O Z
  let R := removed O Z
  let F := Difference O B
  obtain ⟨s₁, hP, hB, s₂, s₃⟩ := comparisons
  change apart g A D Z at s₁
  change validDesign P at hP
  change validDesign B at hB
  change ∀ q, R q → CtfLean.MSeparation.MSeparated g (U A B) v q at s₂
  change apart g A F B at s₃
  have first : (domain.moments P hP).loss coeff ≤ (domain.moments Z hZ).loss coeff :=
    add_score_le hX markov domain (noA Z hZ)
      (fun a ha hd => noA O hO a ha hd.1) (fun _ hd => hd.2.1)
      (fun a ha d hd => s₁ d hd a ha) hZ hP coeff
  have partitionEq : U B R = P := partition (g := h) (A := A) (O := O) (Z := Z)
  have middle : (domain.moments B hB).loss coeff ≤ (domain.moments P hP).loss coeff := by
    have hBR : validDesign (U B R) := partitionEq.symm ▸ hP
    have comparison := remove_score_le hX hread markov domain
      (fun member => member.elim vA (noV B hB)) (fun hv => noV Z hZ hv.1)
      (fun d hd together => together.elim (fun ha => noA Z hZ d ha hd.1) (fun hb => hd.2 hb.1))
      s₂ hB hBR coeff
    have same := loss_at_equal domain partitionEq hBR hP coeff
    exact same ▸ comparison
  have finalEq : U B F = O := by
    funext q
    apply propext
    constructor
    · rintro (b | f)
      · exact b.1
      · exact f.1
    · intro inO
      by_cases inB : B q
      · exact .inl inB
      · exact .inr ⟨inO, inB⟩
  have hBF : validDesign (U B F) := finalEq.symm ▸ hO
  have last := add_score_le hX markov domain (noA B hB)
    (fun a ha hf => noA O hO a ha hf.1) (fun _ hf => hf.2)
    (fun a ha f hf => s₃ f hf a ha) hB hBF coeff
  have same := loss_at_equal domain finalEq hBF hO coeff
  exact (same ▸ last).trans (middle.trans first)

theorem candidate_score_le {g : Diagram (Fin n)} {A Z : Fin n → Prop} {v : Fin n}
    [Fintype (Coords E (mask A))] {read : E v → ℝ}
    (hX : ∀ i, Measurable (X i)) (hread : Measurable read)
    (markov : graphMarkov μ X hX g) (domain : CommonMoments μ X A (read ∘ X v) (valid g A v))
    (irrefl : ∀ u, ¬ g.directed u u) (targetRoot : roots g A v v)
    (hZ : valid g A v Z) (firstCondition : passes g A v) (secondCondition : passesII g A v)
    (coeff : Coords E (mask A) → ℝ) :
    (domain.moments _ (runge_valid irrefl (root_outside_sources targetRoot) targetRoot hZ)).loss coeff ≤
      (domain.moments _ hZ).loss coeff := by
  have vA := root_outside_sources targetRoot
  exact score_le_of_comparisons hX hread markov domain vA
    (fun _ hZ' _ ha hz => source_outside_allowed ha (hZ'.1 hz))
    (fun _ hZ' hz => root_outside_allowed targetRoot (hZ'.1 hz)) hZ
    (runge_valid irrefl vA targetRoot hZ)
    (joint_graphical_sufficiency irrefl vA targetRoot hZ firstCondition secondCondition) coeff

end NPAdjustment.JointSufficiency

#print axioms NPAdjustment.JointSufficiency.candidate_score_le
#print axioms NPAdjustment.JointSufficiency.score_le_of_comparisons
