import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointGlobalMarkov
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointVarianceMoves

/-! An observed graph comparison domain with actual tuple propensities
and common all-action conditional moments. -/

namespace NPAdjustment.JointObservedVariance

open MeasureTheory ProbabilityTheory
open CtfLean.BowDownward CtfLean.MSeparation
open OpenCausalScience.Probability Adjustment.GlobalMarkov
open NPAdjustment.GlobalMarkovLink (mask)
open NPAdjustment.JointVarianceMoves

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {n : ℕ} {E : Fin n → Type*} [∀ i, MeasurableSpace (E i)]
  [∀ i, StandardBorelSpace (E i)] [∀ i, Nonempty (E i)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ∀ i, Ω → E i}

noncomputable abbrev obs (X : ∀ i, Ω → E i) (D : Fin n → Prop) := tuple X (mask D)

noncomputable abbrev sigma (X : ∀ i, Ω → E i) (D : Fin n → Prop) :=
  MeasurableSpace.comap (obs X D) inferInstance

def graphMarkov (μ : Measure Ω) [IsFiniteMeasure μ] (X : ∀ i, Ω → E i)
    (hX : ∀ i, Measurable (X i)) (g : Diagram (Fin n)) : Prop :=
  ∀ A D C, (∀ a, A a → ¬ C a) → (∀ a, A a → ¬ D a) → (∀ d, D d → ¬ C d) →
    (∀ a, A a → ∀ d, D d → MSeparated g C a d) →
      CondIndepFun (sigma X C) (measurable_tuple hX _).comap_le (obs X A) (obs X D) μ

/-- The score associated with an adjustment design includes its own
joint propensity, but the sample, outcome and coefficient row are common. -/
structure CommonMoments (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ∀ i, Ω → E i)
    (A : Fin n → Prop) [Fintype (Coords E (mask A))]
    (y : Ω → ℝ) (valid : (Fin n → Prop) → Prop) where
  outcomeMeasurable : Measurable y
  outcomeSquare : MemLp y 2 μ
  moments : ∀ Z, valid Z → Moments μ (obs X A) y ⟨sigma X Z⟩

omit mΩ [StandardBorelSpace Ω] in
private theorem union_covariate_sigma (X : ∀ i, Ω → E i) (B D : Fin n → Prop) :
    sigma X (NPAdjustment.ConditionII.Union B D) =
      MeasurableSpace.comap (fun ω => (obs X B ω, obs X D ω)) inferInstance := by
  change MeasurableSpace.comap (tuple X (mask (NPAdjustment.ConditionII.Union B D))) inferInstance = _
  rw [JointGlobalMarkov.mask_union]
  exact JointGlobalMarkov.union_tuple_sigma X (mask B) (mask D)

omit [StandardBorelSpace Ω] in
private theorem loss_transport {T : Type*} [MeasurableSpace T] [Fintype T]
    {t : Ω → T} {y : Ω → ℝ} {m k : Conditioning Ω} (eq : m = k)
    (moments : Moments μ t y m) (coeff : T → ℝ) :
    (eq ▸ moments : Moments μ t y k).loss coeff = moments.loss coeff := by
  subst k
  rfl

theorem add_score_le {g : Diagram (Fin n)} {A B D : Fin n → Prop}
    [Fintype (Coords E (mask A))] {y : Ω → ℝ}
    {valid : (Fin n → Prop) → Prop} (hX : ∀ i, Measurable (X i))
    (markov : graphMarkov μ X hX g) (domain : CommonMoments μ X A y valid)
    (AB : ∀ a, A a → ¬ B a) (AD : ∀ a, A a → ¬ D a) (DB : ∀ d, D d → ¬ B d)
    (sep : ∀ a, A a → ∀ d, D d → MSeparated g B a d)
    (base : valid B) (plus : valid (NPAdjustment.ConditionII.Union B D)) (coeff : Coords E (mask A) → ℝ) :
    (domain.moments _ plus).loss coeff ≤ (domain.moments _ base).loss coeff := by
  have eq := congrArg Conditioning.mk (union_covariate_sigma X B D)
  have comparison := add_covariates (measurable_tuple hX _)
    (measurable_tuple hX _) (measurable_tuple hX _) domain.outcomeSquare
    (markov A D B AB AD DB sep).symm (domain.moments _ base)
    (eq ▸ domain.moments _ plus) coeff
  rw [loss_transport eq] at comparison
  exact comparison

theorem outcome_indep {g : Diagram (Fin n)} {A B D : Fin n → Prop} {v : Fin n}
    {read : E v → ℝ} (hX : ∀ i, Measurable (X i)) (hread : Measurable read)
    (markov : graphMarkov μ X hX g)
    (vAB : ¬ NPAdjustment.ConditionII.Union A B v) (vD : ¬ D v)
    (DAB : ∀ d, D d → ¬ NPAdjustment.ConditionII.Union A B d)
    (sep : ∀ d, D d → MSeparated g (NPAdjustment.ConditionII.Union A B) v d) :
    CondIndepFun (MeasurableSpace.comap (fun ω => (obs X A ω, obs X B ω)) inferInstance)
      ((measurable_tuple hX _).prodMk (measurable_tuple hX _)).comap_le
      (obs X D) (read ∘ X v) μ := by
  let S := fun u => u = v
  have both (u : Fin n) (hu : S u) : ¬ NPAdjustment.ConditionII.Union A B u := by
    change u = v at hu
    rw [hu]
    exact vAB
  have notD (u : Fin n) (hu : S u) : ¬ D u := by
    change u = v at hu
    rw [hu]
    exact vD
  have separated (u : Fin n) (hu : S u) (d : Fin n) (hd : D d) :
      MSeparated g (NPAdjustment.ConditionII.Union A B) u d := by
    change u = v at hu
    rw [hu]
    exact sep d hd
  have ci := markov S D (NPAdjustment.ConditionII.Union A B) both notD DAB separated
  let eval : Coords E (mask S) → E v := fun x => x ⟨v, NPAdjustment.GlobalMarkovLink.mask_true.mpr rfl⟩
  have me : Measurable eval := measurable_pi_apply _
  exact JointGlobalMarkov.change_conditioning_sigma
    (m := sigma X (NPAdjustment.ConditionII.Union A B))
    (n := MeasurableSpace.comap (fun ω => (obs X A ω, obs X B ω)) inferInstance)
    (f := obs X D) (g := read ∘ X v)
    (P := μ) _ _ (union_covariate_sigma X A B)
    (ci.symm.comp measurable_id (hread.comp me))

theorem remove_score_le {g : Diagram (Fin n)} {A B D : Fin n → Prop}
    [Fintype (Coords E (mask A))] {v : Fin n} {read : E v → ℝ}
    {valid : (Fin n → Prop) → Prop} (hX : ∀ i, Measurable (X i)) (hread : Measurable read)
    (markov : graphMarkov μ X hX g) (domain : CommonMoments μ X A (read ∘ X v) valid)
    (vAB : ¬ NPAdjustment.ConditionII.Union A B v) (vD : ¬ D v)
    (DAB : ∀ d, D d → ¬ NPAdjustment.ConditionII.Union A B d)
    (sep : ∀ d, D d → MSeparated g (NPAdjustment.ConditionII.Union A B) v d)
    (base : valid B) (plus : valid (NPAdjustment.ConditionII.Union B D)) (coeff : Coords E (mask A) → ℝ) :
    (domain.moments _ base).loss coeff ≤ (domain.moments _ plus).loss coeff := by
  have eq := congrArg Conditioning.mk (union_covariate_sigma X B D)
  have comparison := remove_covariates (measurable_tuple hX _)
    (measurable_tuple hX _) (measurable_tuple hX _) domain.outcomeMeasurable domain.outcomeSquare
    (outcome_indep hX hread markov vAB vD DAB sep) (domain.moments _ base)
    (eq ▸ domain.moments _ plus)
    ((domain.moments _ base).realized (measurable_tuple hX _) (measurable_tuple hX _) domain.outcomeSquare) coeff
  rw [loss_transport eq] at comparison
  exact comparison

/-- Equality of the actual scores under both of the separation conditions. -/
theorem score_eq_of_separated_superset {g : Diagram (Fin n)} {A B D : Fin n → Prop}
    [Fintype (Coords E (mask A))] {v : Fin n} {read : E v → ℝ}
    {valid : (Fin n → Prop) → Prop} (hX : ∀ i, Measurable (X i)) (hread : Measurable read)
    (markov : graphMarkov μ X hX g) (domain : CommonMoments μ X A (read ∘ X v) valid)
    (AB : ∀ a, A a → ¬ B a) (AD : ∀ a, A a → ¬ D a) (DB : ∀ d, D d → ¬ B d)
    (vAB : ¬ NPAdjustment.ConditionII.Union A B v) (vD : ¬ D v)
    (tSep : ∀ a, A a → ∀ d, D d → MSeparated g B a d)
    (ySep : ∀ d, D d → MSeparated g (NPAdjustment.ConditionII.Union A B) v d)
    (base : valid B) (plus : valid (NPAdjustment.ConditionII.Union B D)) (coeff : Coords E (mask A) → ℝ) :
    (domain.moments _ plus).score coeff =ᵐ[μ] (domain.moments _ base).score coeff := by
  have eq := congrArg Conditioning.mk (union_covariate_sigma X B D)
  let coarse := domain.moments _ base
  let fine := eq ▸ domain.moments _ plus
  have same : fine.score coeff = (domain.moments _ plus).score coeff := by
    have transport {m k : Conditioning Ω} (same : m = k)
        (moments : Moments μ (obs X A) (read ∘ X v) m) :
        (same ▸ moments : Moments μ (obs X A) (read ∘ X v) k).score coeff = moments.score coeff := by
      subst k
      rfl
    exact transport eq _
  rw [← same]
  exact adjustment_influence_eq_of_two_condIndep _ _ _ _
    (measurable_tuple hX _) (measurable_tuple hX _) (measurable_tuple hX _) domain.outcomeMeasurable
    (markov A D B AB AD DB tSep).symm
    (outcome_indep hX hread markov vAB vD
      (fun d hd cond => cond.elim (fun a => AD d a hd) (DB d hd)) ySep)
    coeff fine.regression coarse.regression (domain.outcomeSquare.integrable (by norm_num))
    (fun a => (coarse.regSquare a).integrable (by norm_num)) coarse.regMeas
    (coarse.realized (measurable_tuple hX _) (measurable_tuple hX _) domain.outcomeSquare).first
    fine.first coarse.positive

end NPAdjustment.JointObservedVariance

#print axioms NPAdjustment.JointObservedVariance.add_score_le
#print axioms NPAdjustment.JointObservedVariance.remove_score_le
#print axioms NPAdjustment.JointObservedVariance.score_eq_of_separated_superset
