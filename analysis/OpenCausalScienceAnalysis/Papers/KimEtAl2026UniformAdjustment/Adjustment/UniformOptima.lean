import Mathlib.Order.Basic

/-!
Quantifiers in the NP manuscript (Overleaf f579686), Theorem 1, Theorem 4,
and the uniform-information and nondomination corollaries.

A model index contains any treatment action needed for the criterion.
All scores have minimization orientation; use the negative of information
for its separate finite-information domain.
-/

namespace NPAdjustment

universe u v w

variable {SetOfCovariates : Type u} {ModelIndex : Type v} {Score : Type w}
variable [Preorder Score]

def Uniform
    (valid : SetOfCovariates → Prop) (loss : ModelIndex → SetOfCovariates → Score)
    (z : SetOfCovariates) : Prop :=
  valid z ∧ ∀ p z', valid z' → loss p z ≤ loss p z'

def StrictDefeat
    (valid : SetOfCovariates → Prop) (loss : ModelIndex → SetOfCovariates → Score)
    (z : SetOfCovariates) : Prop :=
  ∃ p z', valid z' ∧ loss p z' < loss p z

/-- The fixed-graph obligations used in candidate completeness.
The class represents the valid supersets of the Runge candidate
whose extra variables are separated from treatment. -/
structure CandidateComparison
    (valid eqClass : SetOfCovariates → Prop) (loss : ModelIndex → SetOfCovariates → Score)
    (runge : SetOfCovariates) : Prop where
  candidate_mem : eqClass runge
  valid_of_mem : ∀ z, eqClass z → valid z
  tie : ∀ z, eqClass z → ∀ p, loss p z = loss p runge
  strict_outside : ∀ z, valid z → ¬ eqClass z → ∃ p, loss p runge < loss p z

variable
    {valid eqClass : SetOfCovariates → Prop} {loss : ModelIndex → SetOfCovariates → Score}
    {runge : SetOfCovariates}

theorem not_uniform_of_strict_defeat {z : SetOfCovariates}
    (h : StrictDefeat valid loss z) : ¬ Uniform valid loss z := by
  rintro ⟨_, hAll⟩
  obtain ⟨p, z', hz', hLt⟩ := h
  exact (not_le_of_gt hLt) (hAll p z' hz')

theorem uniform_iff_mem_and_candidate
    (facts : CandidateComparison valid eqClass loss runge) (z : SetOfCovariates) :
    Uniform valid loss z ↔ eqClass z ∧ Uniform valid loss runge := by
  constructor
  · intro hz
    have hr := facts.valid_of_mem _ facts.candidate_mem
    have hmem : eqClass z := by
      by_contra hout
      obtain ⟨p, hLt⟩ := facts.strict_outside z hz.1 hout
      exact (not_le_of_gt hLt) (hz.2 p runge hr)
    refine ⟨hmem, hr, ?_⟩
    intro p z' hz'
    rw [← facts.tie z hmem p]
    exact hz.2 p z' hz'
  · rintro ⟨hmem, hr⟩
    refine ⟨facts.valid_of_mem z hmem, ?_⟩
    intro p z' hz'
    rw [facts.tie z hmem p]
    exact hr.2 p z' hz'

theorem candidate_completeness (facts : CandidateComparison valid eqClass loss runge) :
    (∃ z, Uniform valid loss z) ↔ Uniform valid loss runge := by
  constructor
  · rintro ⟨z, hz⟩
    exact ((uniform_iff_mem_and_candidate facts z).1 hz).2
  · intro hr
    exact ⟨runge, hr⟩

theorem no_uniform_of_candidate_defeat (facts : CandidateComparison valid eqClass loss runge)
    (h : StrictDefeat valid loss runge) : ¬ ∃ z, Uniform valid loss z :=
  fun hBest => not_uniform_of_strict_defeat h ((candidate_completeness facts).1 hBest)

/-- Theorem 4 uses a sufficiency comparison and two different witness constructions. -/
structure ConditionComparison
    (valid : SetOfCovariates → Prop) (loss : ModelIndex → SetOfCovariates → Score)
    (runge : SetOfCovariates) (condI condII : Prop) : Prop where
  sufficient : condI → condII → Uniform valid loss runge
  witnessI : ¬ condI → StrictDefeat valid loss runge
  witnessII : ¬ condII → StrictDefeat valid loss runge

theorem uniform_candidate_iff_conditions {condI condII : Prop}
    (conditions : ConditionComparison valid loss runge condI condII) :
    Uniform valid loss runge ↔ condI ∧ condII := by
  constructor
  · intro hBest
    refine ⟨?_, ?_⟩
    · by_contra hI
      exact not_uniform_of_strict_defeat (conditions.witnessI hI) hBest
    · by_contra hII
      exact not_uniform_of_strict_defeat (conditions.witnessII hII) hBest
  · rintro ⟨hI, hII⟩
    exact conditions.sufficient hI hII

theorem graphical_optimizer_collection {condI condII : Prop}
    (facts : CandidateComparison valid eqClass loss runge)
    (conditions : ConditionComparison valid loss runge condI condII) (z : SetOfCovariates) :
    Uniform valid loss z ↔ eqClass z ∧ condI ∧ condII := by
  rw [uniform_iff_mem_and_candidate facts z, uniform_candidate_iff_conditions conditions]

/-- Equal uniform optimizers across two criteria, with no map between their pointwise orders,
and with potentially different distribution and score types. -/
theorem shared_optimizer_collection
    {OtherModelIndex : Type*} {OtherScore : Type*} [Preorder OtherScore]
    {otherLoss : OtherModelIndex → SetOfCovariates → OtherScore} {condI condII : Prop}
    (facts : CandidateComparison valid eqClass loss runge)
    (conditions : ConditionComparison valid loss runge condI condII)
    (otherFacts : CandidateComparison valid eqClass otherLoss runge)
    (otherConditions : ConditionComparison valid otherLoss runge condI condII)
    (z : SetOfCovariates) : Uniform valid loss z ↔ Uniform valid otherLoss z :=
  (graphical_optimizer_collection facts conditions z).trans
    (graphical_optimizer_collection otherFacts otherConditions z).symm

theorem ssr_optimal_iff [PartialOrder SetOfCovariates] {condI condII : Prop}
    (facts : CandidateComparison valid eqClass loss runge)
    (conditions : ConditionComparison valid loss runge condI condII)
    (contains_candidate : ∀ z, eqClass z → runge ≤ z)
    (ssr : SetOfCovariates) (ssr_subset : ssr ≤ runge) :
    Uniform valid loss ssr ↔ condI ∧ condII ∧ ssr = runge := by
  rw [graphical_optimizer_collection facts conditions ssr]
  constructor
  · rintro ⟨hm, hI, hII⟩
    exact ⟨hI, hII, le_antisymm ssr_subset (contains_candidate ssr hm)⟩
  · rintro ⟨hI, hII, rfl⟩
    exact ⟨facts.candidate_mem, hI, hII⟩

theorem no_uniform_strict_improvement (facts : CandidateComparison valid eqClass loss runge) :
    ¬ ∃ z, valid z ∧ (∀ p, loss p z ≤ loss p runge) ∧ (∃ p, loss p z < loss p runge) := by
  rintro ⟨z, hz, hAll, p, hSome⟩
  by_cases hmem : eqClass z
  · rw [facts.tie z hmem p] at hSome
    exact (lt_irrefl _) hSome
  · obtain ⟨p', hStrict⟩ := facts.strict_outside z hz hmem
    exact (not_le_of_gt hStrict) (hAll p')

end NPAdjustment

#print axioms NPAdjustment.candidate_completeness
#print axioms NPAdjustment.no_uniform_of_candidate_defeat
#print axioms NPAdjustment.graphical_optimizer_collection
#print axioms NPAdjustment.shared_optimizer_collection
#print axioms NPAdjustment.ssr_optimal_iff
#print axioms NPAdjustment.no_uniform_strict_improvement
