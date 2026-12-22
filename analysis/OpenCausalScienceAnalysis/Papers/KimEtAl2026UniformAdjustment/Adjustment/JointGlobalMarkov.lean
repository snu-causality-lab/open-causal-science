import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.Adapters.GlobalMarkov

/-! Conditional independence of the actual treatment tuple in a full DAG. -/

namespace NPAdjustment.JointGlobalMarkov

open MeasureTheory ProbabilityTheory
open CtfLean.BowDownward CtfLean.MSeparation
open NPAdjustment.DagAdjustmentCompletion NPAdjustment.GlobalMarkovLink
open OpenCausalScience OpenCausalScience.Probability OpenCausalScience.Moralization
open Adjustment.GlobalMarkov
open OpenCausalScience.Papers.KimEtAl2026.BayesBallCorrectness (Conditioning)

variable {n : ℕ} {e : Rel (Fin n)} {rank : Fin n → ℕ}
  {ranked : ∀ {u v}, e u v → rank u < rank v}

/-- Pairwise graphical separation between two sets of endpoints gives
conditional independence of the complete coordinate tuples under the DAG SCM. -/
theorem condIndep_of_separated_tuples {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Fin n → Type*} [∀ i, MeasurableSpace (E i)]
    [∀ i, StandardBorelSpace (E i)] [∀ i, Nonempty (E i)] {N : Fin n → Type*}
    [∀ i, MeasurableSpace (N i)] [∀ i, StandardBorelSpace (N i)] [∀ i, Nonempty (N i)]
    {X : ∀ i, Ω → E i} {U : ∀ i, Ω → N i}
    {f : ∀ i, Coords E (parentMask (toDAG e rank ranked) i) × N i → E i}
    (model : IsDagSCM P (toDAG e rank ranked) X U f) {A D C : Fin n → Prop}
    (AC : ∀ a, A a → ¬ C a) (AD : ∀ a, A a → ¬ D a) (DC : ∀ d, D d → ¬ C d)
    (separated : ∀ a, A a → ∀ d, D d → MSeparated (dagView e) C a d) :
    CondIndepFun (MeasurableSpace.comap (tuple X (mask C)) inferInstance)
      (measurable_tuple (measurable_of_scm model) _).comap_le
      (tuple X (mask A)) (tuple X (mask D)) P := by
  let G := toDAG e rank ranked
  let Q : Query G := ⟨mask A, mask D, Conditioning.ofPredicate G (mask C)⟩
  have leftOutside : CI.Disjoint Q.left Q.condition.member := by
    intro a ha
    change mask C a = false
    rw [← Bool.not_eq_true, mask_true]
    exact AC a (mask_true.mp ha)
  have rightOutside : CI.Disjoint Q.right Q.condition.member := by
    intro d hd
    change mask C d = false
    rw [← Bool.not_eq_true, mask_true]
    exact DC d (mask_true.mp hd)
  have noConnection : ¬ Q.DConnection := by
    rintro ⟨a, d, ha, hd, connected⟩
    have aA : A a := mask_true.mp ha
    have dD : D d := mask_true.mp hd
    have distinct : a ≠ d := fun same => AD a aA (same.symm ▸ dD)
    exact separated a aA d dD
      ((dconnected_iff_mconnected distinct (AC a aA) (DC d dD)).mp connected)
  exact scm_global_markov model toDAG_distinct_rank Q leftOutside rightOutside noConnection


theorem mask_union (A C : Fin n → Prop) : mask (NPAdjustment.ConditionII.Union A C) = CI.union (mask A) (mask C) := by
  classical
  funext i
  by_cases ha : A i <;> by_cases hc : C i <;> simp [mask, NPAdjustment.ConditionII.Union, CI.union, ha, hc]

/-- Conditioning on two tuples together and conditioning on their union
generate the same sigma algebra. -/
theorem union_tuple_sigma {Ω : Type*} {E : Fin n → Type*} [∀ i, MeasurableSpace (E i)]
    [∀ i, StandardBorelSpace (E i)] [∀ i, Nonempty (E i)]
    (X : ∀ i, Ω → E i) (A B : CI.Mask n) :
    MeasurableSpace.comap (tuple X (CI.union A B)) inferInstance =
      MeasurableSpace.comap (fun ω => (tuple X A ω, tuple X B ω)) inferInstance := by
  apply le_antisymm
  · exact MeasurableSpace.comap_le_comap_of_eq_comp (joinUnion A B) (measurable_joinUnion A B)
      (funext (tuple_union X A B))
  · exact MeasurableSpace.comap_le_comap_of_eq_comp (splitUnion (E := E) A B)
      (measurable_splitUnion A B) (funext (tuple_split X A B))

theorem change_conditioning_sigma {Ω E F : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    {m n : MeasurableSpace Ω} {f : Ω → E} {g : Ω → F} {P : @Measure Ω mΩ}
    [IsFiniteMeasure P]
    (hm : m ≤ mΩ) (hn : n ≤ mΩ) (eq : m = n) :
    CondIndepFun m hm f g P → CondIndepFun n hn f g P := by
  subst n
  exact id

set_option maxHeartbeats 600000 in
/-- Conditional independence for the deletion step, with the entire actual
treatment vector and the retained covariates in the conditioning argument. -/
theorem outcome_condIndep_of_separation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Fin n → Type*} [∀ i, MeasurableSpace (E i)]
    [∀ i, StandardBorelSpace (E i)] [∀ i, Nonempty (E i)] {N : Fin n → Type*}
    [∀ i, MeasurableSpace (N i)] [∀ i, StandardBorelSpace (N i)] [∀ i, Nonempty (N i)]
    {X : ∀ i, Ω → E i} {U : ∀ i, Ω → N i}
    {f : ∀ i, Coords E (parentMask (toDAG e rank ranked) i) × N i → E i}
    (model : IsDagSCM P (toDAG e rank ranked) X U f) {A D C : Fin n → Prop} {y : Fin n}
    (yOutside : ¬ NPAdjustment.ConditionII.Union A C y) (DC : ∀ d, D d → ¬ NPAdjustment.ConditionII.Union A C d) (yNotD : ¬ D y)
    (sep : ∀ d, D d → MSeparated (dagView e) (NPAdjustment.ConditionII.Union A C) y d) :
    CondIndepFun (MeasurableSpace.comap
      (fun ω => (tuple X (mask A) ω, tuple X (mask C) ω)) inferInstance)
      ((measurable_tuple (measurable_of_scm model) _).prodMk
        (measurable_tuple (measurable_of_scm model) _)).comap_le
      (tuple X (mask D)) (X y) P := by
  have ci := condIndep_of_setSeparated model yOutside yNotD DC sep
  let pair := fun ω => (tuple X (mask A) ω, tuple X (mask C) ω)
  have eq : MeasurableSpace.comap (tuple X (mask (NPAdjustment.ConditionII.Union A C))) inferInstance =
      MeasurableSpace.comap pair inferInstance := by
    rw [mask_union]
    exact union_tuple_sigma X (mask A) (mask C)
  exact change_conditioning_sigma (m := MeasurableSpace.comap (tuple X (mask (NPAdjustment.ConditionII.Union A C))) inferInstance)
    (n := MeasurableSpace.comap pair inferInstance) (f := tuple X (mask D)) (g := X y) (P := P)
    (measurable_tuple (measurable_of_scm model) _).comap_le
    ((measurable_tuple (measurable_of_scm model) _).prodMk
      (measurable_tuple (measurable_of_scm model) _)).comap_le eq ci


end NPAdjustment.JointGlobalMarkov

#print axioms NPAdjustment.JointGlobalMarkov.condIndep_of_separated_tuples

#print axioms NPAdjustment.JointGlobalMarkov.outcome_condIndep_of_separation
