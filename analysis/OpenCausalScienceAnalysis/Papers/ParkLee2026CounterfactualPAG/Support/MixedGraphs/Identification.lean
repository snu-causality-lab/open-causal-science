import Std

namespace CtfLean

/-- Identifiability where a query is defined. The source type records the available data. -/
def Identifiable {Model Source Answer : Type _}
    (source : Model → Source) (defined : Model → Prop) (query : Model → Answer) : Prop :=
  ∀ ⦃m₁ m₂ : Model⦄, defined m₁ → defined m₂ →
    source m₁ = source m₂ → query m₁ = query m₂

/-- The existential estimand statement is equivalent to the pairwise definition.
This proof permits an arbitrary value on data not realized by an admissible model. -/
theorem identifiable_iff_exists_estimand {Model Source Answer : Type _}
    [Nonempty Answer] (source : Model → Source) (defined : Model → Prop)
    (query : Model → Answer) :
    Identifiable source defined query ↔
      ∃ estimate : Source → Answer, ∀ m, defined m → estimate (source m) = query m := by
  constructor
  · intro h
    classical
    let estimate (input : Source) : Answer :=
      if available : ∃ m, defined m ∧ source m = input then
        query (Classical.choose available)
      else Classical.choice inferInstance
    refine ⟨estimate, ?_⟩
    intro m hm
    have available : ∃ m', defined m' ∧ source m' = source m := ⟨m, hm, rfl⟩
    dsimp only [estimate]
    rw [dite_eq_left available]
    exact h (Classical.choose_spec available).1 hm (Classical.choose_spec available).2
  · rintro ⟨estimate, hEstimate⟩ m₁ m₂ h₁ h₂ hData
    calc
      query m₁ = estimate (source m₁) := (hEstimate m₁ h₁).symm
      _ = estimate (source m₂) := congrArg estimate hData
      _ = query m₂ := hEstimate m₂ h₂

/-- Fix the alphabet before comparing models, and then quantify over admissible alphabets. -/
def UniformlyIdentifiable {Alphabet : Type _} (admissible : Alphabet → Prop)
    (Model Source : Alphabet → Type _) {Answer : Type _}
    (source : (a : Alphabet) → Model a → Source a)
    (defined : (a : Alphabet) → Model a → Prop)
    (query : (a : Alphabet) → Model a → Answer) : Prop :=
  ∀ a, admissible a → Identifiable (source a) (defined a) (query a)

/-- A same-alphabet countermodel pair refutes uniform identifiability. -/
theorem counterpair_refutes_uniform_identifiability {Alphabet : Type _}
    {admissible : Alphabet → Prop} {Model Source : Alphabet → Type _} {Answer : Type _}
    {source : (a : Alphabet) → Model a → Source a}
    {defined : (a : Alphabet) → Model a → Prop}
    {query : (a : Alphabet) → Model a → Answer}
    {a : Alphabet} (ha : admissible a) {m₁ m₂ : Model a}
    (h₁ : defined a m₁) (h₂ : defined a m₂)
    (hData : source a m₁ = source a m₂) (hQuery : query a m₁ ≠ query a m₂) :
    ¬ UniformlyIdentifiable admissible Model Source source defined query := by
  intro h
  exact hQuery (h a ha h₁ h₂ hData)

/-- The semantic part of PAG Appendix D's factual-conditioning reduction, for
rational probabilities. The observational denominator is common on equal inputs. -/
theorem factual_ratio_iff_joint {Model Source : Type _}
    (source : Model → Source) (defined : Model → Prop)
    (numerator denominator : Model → Rat)
    (hDenNonzero : ∀ m, defined m → denominator m ≠ 0)
    (hDenCommon : Identifiable source defined denominator) :
    Identifiable source defined (fun m => numerator m / denominator m) ↔
      Identifiable source defined numerator := by
  constructor
  · intro hRatio m₁ m₂ h₁ h₂ hData
    have den := hDenCommon h₁ h₂ hData
    have ratio := hRatio h₁ h₂ hData
    change numerator m₁ / denominator m₁ = numerator m₂ / denominator m₂ at ratio
    rw [← den] at ratio
    have scaled := congrArg (fun a : Rat => a * denominator m₁) ratio
    simpa only [Rat.div_mul_cancel (hDenNonzero m₁ h₁)] using scaled
  · intro hJoint m₁ m₂ h₁ h₂ hData
    change numerator m₁ / denominator m₁ = numerator m₂ / denominator m₂
    rw [hJoint h₁ h₂ hData, hDenCommon h₁ h₂ hData]

/-- Cancel one common nonzero rational factor while keeping the original event's
probability definition separate from any interventional kernel. -/
theorem cancel_common_factor {Weight : Type _} [Lean.Grind.Field Weight]
    (common numerator denominator : Weight) (hCommon : common ≠ 0) :
    (common * numerator) / (common * denominator) = numerator / denominator := by
  open Lean.Grind in
  have mulLeftComm (a b c : Weight) : a * (b * c) = b * (a * c) := by
    rw [← Semiring.mul_assoc, CommSemiring.mul_comm a b, Semiring.mul_assoc]
  rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.inv_mul, Lean.Grind.Field.div_eq_mul_inv]
  calc
    common * numerator * (common⁻¹ * denominator⁻¹) =
        (numerator * denominator⁻¹) * (common * common⁻¹) := by
      simp only [Lean.Grind.CommSemiring.mul_comm, mulLeftComm, Lean.Grind.Semiring.mul_assoc]
    _ = numerator * denominator⁻¹ := by
      rw [Lean.Grind.Field.mul_inv_cancel hCommon, Lean.Grind.Semiring.mul_one]

/-- If both residual probabilities are identified, a common event factor can
cancel even when the factor itself is not identified. This checks only the
sufficiency implication given the two event-product equalities. -/
theorem identifiable_after_cancellation {Model Source : Type _}
    (source : Model → Source) (defined : Model → Prop)
    (joint evidence common numerator denominator : Model → Rat)
    (hJoint : ∀ m, defined m → joint m = common m * numerator m)
    (hEvidence : ∀ m, defined m → evidence m = common m * denominator m)
    (hEvidenceNonzero : ∀ m, defined m → evidence m ≠ 0)
    (hNumeratorId : Identifiable source defined numerator)
    (hDenominatorId : Identifiable source defined denominator) :
    Identifiable source defined (fun m => joint m / evidence m) := by
  have reduced : ∀ m, defined m → joint m / evidence m = numerator m / denominator m := by
    intro m hm
    have hn : common m ≠ 0 := by
      intro hz
      apply hEvidenceNonzero m hm
      rw [hEvidence m hm, hz, Rat.zero_mul]
    rw [hJoint m hm, hEvidence m hm, cancel_common_factor _ _ _ hn]
  intro m₁ m₂ h₁ h₂ hData
  change joint m₁ / evidence m₁ = joint m₂ / evidence m₂
  rw [reduced m₁ h₁, reduced m₂ h₂, hNumeratorId h₁ h₂ hData, hDenominatorId h₁ h₂ hData]

section DiagramAgreement

variable {Diagram Source Answer : Type _} {Model : Diagram → Type _}
variable (source : (g : Diagram) → Model g → Source)
variable (query : (g : Diagram) → Model g → Answer)

/-- Cross-diagram comparison considers only source values realized in both models. -/
def AgreeOnSharedSources (formula : Diagram → Source → Answer) : Prop :=
  ∀ (g₁ g₂ : Diagram) (m₁ : Model g₁) (m₂ : Model g₂),
    source g₁ m₁ = source g₂ m₂ → formula g₁ (source g₁ m₁) = formula g₂ (source g₂ m₂)

/-- Semantic gluing for the complete PAG procedure. The theorem assumes each
fixed-diagram formula is correct; it neither constructs the graph cover nor
proves that its returned formulas agree. -/
theorem across_diagrams_iff_formulas_agree (formula : Diagram → Source → Answer)
    (hFormula : ∀ g m, formula g (source g m) = query g m) :
    Identifiable (fun pair : Sigma Model => source pair.1 pair.2)
      (fun _ => True) (fun pair => query pair.1 pair.2) ↔
      AgreeOnSharedSources source formula := by
  constructor
  · intro h g₁ g₂ m₁ m₂ hData
    rw [hFormula, hFormula]
    exact h (m₁ := ⟨g₁, m₁⟩) (m₂ := ⟨g₂, m₂⟩) trivial trivial hData
  · intro h pair₁ pair₂ _ _ hData
    change query pair₁.1 pair₁.2 = query pair₂.1 pair₂.2
    rw [← hFormula pair₁.1 pair₁.2, ← hFormula pair₂.1 pair₂.2]
    exact h pair₁.1 pair₂.1 pair₁.2 pair₂.2 hData

end DiagramAgreement

#print axioms identifiable_iff_exists_estimand
#print axioms counterpair_refutes_uniform_identifiability
#print axioms factual_ratio_iff_joint
#print axioms identifiable_after_cancellation
#print axioms across_diagrams_iff_formulas_agree

end CtfLean
